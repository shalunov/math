import Solution.Headline
import Solution.Words

/-! ## A charged evaluation pass and padded integer costs
   Each emitted mask may be stored by handle. A read and selection,
   an accumulator update and a list advance are reserved per term
   in addition to the intersection scan. -/
open Finset
namespace Cube.Fit.Bounded
variable {V : Type} [DecidableEq V] [Fintype V] {m : ℕ} {vs : List V}
variable {K : Type} [AddCommMonoid K]

omit [Fintype V] in
def readList (vs : List V) (T : Finset V) : List (Finset V × K) → K × ℕ
  | [] => (0,1)
  | e :: l =>
    let x := Sparse.scan e.1 T vs
    let rest := readList vs T l
    ((if x.1 then e.2 else 0) + rest.1, rest.2 + (x.2+4))

omit [Fintype V] in
theorem readList_spec (hv : ∀ i, i ∈ vs) (T : Finset V) (l : List (Finset V × K)) :
    (readList vs T l).1 = (l.map fun e => if (T ∩ e.1).Nonempty then e.2 else 0).sum ∧
    (readList vs T l).2 = 1 + l.length*(1 + 4*vs.length + 4) := by
  induction l with
  | nil => simp [readList]
  | cons e l ih =>
    have h : (Sparse.scan e.1 T vs).1 = true ↔ (T ∩ e.1).Nonempty := by
      rw [(Sparse.scan_spec _ _ _).1]
      constructor
      · rintro ⟨i,_,he,ht⟩
        exact ⟨i,mem_inter.mpr ⟨ht,he⟩⟩
      · rintro ⟨i,hi⟩
        exact ⟨i,hv i,(mem_inter.mp hi).2,(mem_inter.mp hi).1⟩
    simp only [readList,h,ih.1,ih.2,List.map_cons,List.sum_cons,List.length_cons,
      (Sparse.scan_spec _ _ _).2,Nat.add_mul,one_mul,Nat.add_assoc,and_self]

/-- The predictor stores 99k with the fit. Reserve two operations for
    reading the divisor and dividing the accumulated sum. -/
def queryMaxOps (n m : ℕ) := 1 + m*callsMax n m*(1+4*n+4) + 2

theorem polyQuery : Poly3 (fun _ n m => queryMaxOps n m) :=
  Poly3.add (Poly3.add (.lit 1) (.mul (.mul .count polyCalls)
    (.add (.add (.lit 1) (.mul (.lit 4) .size)) (.lit 4)))) (.lit 2)

lemma query_ops (nv : vs.Nodup) (hv : ∀ i, i ∈ vs) (T : Finset V) (l : List (Finset V × K))
    (hl : l.length ≤ m*callsMax (Fintype.card V) m) :
    (readList vs T l).2 + 2 ≤ queryMaxOps (Fintype.card V) m := by
  have a : vs.length ≤ Fintype.card V := by
    rw [← List.toFinset_card_of_nodup nv]
    exact card_le_univ _
  rw [(readList_spec hv T l).2]
  unfold queryMaxOps
  gcongr

theorem query_real (nv : vs.Nodup) (hv : ∀ i, i ∈ vs) (s : Sample V m) (T : Finset V) :
    let run := readList vs T (sparse vs s)
    run.1 / (99*(Learner.factor V:ℝ)) = sparsePredict (sparse vs s) T ∧
    run.2 + 2 ≤ queryMaxOps (Fintype.card V) m := by
  refine ⟨?_,query_ops nv hv T _ (exact_real_time nv s).2.2⟩
  simp only [(readList_spec hv T (sparse vs s)).1,sparsePredict,evalAtoms,hit,mul_ite,mul_one,mul_zero]

namespace Rational
def queryMaxBits (b n m : ℕ) :=
  queryMaxOps n m * Coin.tariff (2*registerWidth b n m)

theorem polyQueryBits : Poly3 queryMaxBits :=
  polyQuery.mul (Poly3.mul (.lit 64) (.pow 3 (.add
    (.mul (.lit 2) Certificate.register.proof) (.lit 2))))

theorem query_rat (nv : vs.Nodup) (hv : ∀ i, i ∈ vs) (s : Sample V m) (T : Finset V) :
    let run := readList vs T (train vs s)
    let b := sampleBits s
    let w := registerWidth b (Fintype.card V) m
    run.1 / (99*Learner.factor V) = predict (train vs s) T ∧
    (run.2+2) * Words.cost (2*w) ≤ queryMaxBits b (Fintype.card V) m := by
  exact ⟨congrArg (fun x : ℚ => x / (99*Learner.factor V)) (readList_spec hv T (train vs s)).1,
    Nat.mul_le_mul (query_ops nv hv T _ (count_bound vs s)) (Words.cost_le _)⟩

theorem train_words (nv : vs.Nodup) (s : Sample V m) :
    let b := sampleBits s
    let w := registerWidth b (Fintype.card V) m
    Widths b vs s ∧
    work vs (liftSample s) * Words.cost (2*w) ≤ bitMax b (Fintype.card V) b := by
  exact ⟨(encoded_time nv s).2.1,
    (Nat.mul_le_mul_left _ (Words.cost_le _)).trans (bit_time_length nv s)⟩
end Rational
end Cube.Fit.Bounded
