import Solution.Bounded

/-! ## Outer loop horizon and input widths of the inner oracle

Here n and m bound the ground set and sample cardinalities. Each outer
iteration makes at most one separation request. A uniform bound on the
arguments holds even on iterations where the request is skipped. -/

namespace Cube.Fit.Bounded
open Coin Learner

def callsMax (n m : ℕ) := 40000 * (2*m*(78*157*n*m)^2) + 1
def dataMax (n m : ℕ) := n + 2*((10 + m*(11+m)) + 10) + 2
def queryMax (n m : ℕ) := Project.queryWidth (dataMax n m) m (callsMax n m)

lemma root_bound (n : ℕ) : root n ≤ n := by
  induction n with
  | zero => simp [root]
  | succ n ih => rw [root];split <;> omega

theorem calls_max (V I : Type) [Fintype V] [Fintype I] {n m : ℕ}
    (hV : Fintype.card V ≤ n) (hI : Fintype.card I ≤ m) :
    Project.calls (Fintype.card I) (factor V) ≤ callsMax n m := by
  have hr := (root_bound _).trans hV
  have a : 40000 * (2*Fintype.card I*(78*157*root (Fintype.card V)*Fintype.card I)^2) ≤
      40000 * (2*m*(78*157*n*m)^2) := by gcongr
  unfold Project.calls callsMax
  apply Nat.add_le_add _ le_rfl
  rw [Nat.ceil_le]
  unfold Project.speed Project.width factor
  exact_mod_cast a

lemma query_mono {d m M T U : ℕ} (hm : m ≤ M) (ht : T ≤ U) :
    Project.queryWidth d m T ≤ Project.queryWidth d M U := by
  dsimp only [Project.queryWidth,Project.debt]
  gcongr

lemma data_query (n m : ℕ) : dataMax n m ≤ queryMax n m := by
  dsimp only [queryMax,Project.queryWidth]
  omega

lemma input_bits {m M N : ℕ} (hm : M ≤ m) (hN : N ≤ Round.bits M) :
    N ≤ 10 + m*(11+m) := by
  refine hN.trans ((Round.bits_polynomial M).trans ?_)
  gcongr

variable {I V : Type} [Fintype V] [Fintype I] {n m N : ℕ}

lemma factor_bits (V : Type) [Fintype V] (hV : Fintype.card V ≤ n) :
    Small (dataMax n m) (factor V) := by
  apply (Small.nat (root (Fintype.card V))).mono
  exact ((root_bound _).trans hV).trans (by unfold dataMax;omega)

omit [Fintype I] in
lemma label_width (y : I → ℕ) (hN : N ≤ 10 + m*(11+m)) (hy : ∀ i, y i ≤ 2^N) (i : I) :
    Small (dataMax n m) (rationals y i) := by
  have a : Small N (y i:ℚ) := by
    constructor
    · simpa using hy i
    · simp [Nat.one_le_pow]
  exact (a.div Round.small1000).mono (by unfold dataMax;omega)

lemma scale_width {y : ℕ} (hN : N ≤ 10 + m*(11+m)) (hp : 0 < y) (hy : y ≤ 2^N) :
    Small (dataMax n m) (roundedScale N y) := by
  obtain ⟨lo,hi⟩ := rounded_size hp hy
  have h : Small (2*(N+10)+2) (roundedScale N y) := ⟨lo.le,hi.le⟩
  exact h.mono (by unfold dataMax;omega)

variable [DecidableEq V] [DecidableEq I]

omit [Fintype V] [DecidableEq I] in
private lemma count_run (A : I → Finset V) (v : I → ℚ) (k : ℚ)
    (sep : (I → ℚ) → (I → ℚ) → Finset V) (T : ℕ) :
    (Project.run A v k sep T).atoms.length = T := by
  induction T with
  | zero => rfl
  | succ j ih => simp only [Project.run,Project.step,List.length_cons,ih]

theorem block_length (vs : List V) (js : List I) (A : I → Finset V)
    (y : I → ℕ) (N : ℕ) (hV : Fintype.card V ≤ n) (hI : Fintype.card I ≤ m) :
    (solveBlock vs js A y N).length ≤ callsMax n m := by
  simp only [solveBlock,Project.atoms,List.length_map,count_run]
  exact calls_max V I hV hI

/-- Uniform magnitude bounds for all five rational inputs to the actual
    block oracle. Query vectors come from the two state vectors at time T. -/
theorem block_query_bounds (vs : List V) (js : List I) (A : I → Finset V) (y : I → ℕ)
    (hV : Fintype.card V ≤ n) (hI : Fintype.card I ≤ m)
    (hN : N ≤ 10 + m*(11+m)) (hp : ∀ i, 0 < y i) (hy : ∀ i, y i ≤ 2^N)
    (T : ℕ) (ht : T ≤ Project.calls (Fintype.card I) (factor V)) :
    let v := rationals y
    let t := fun j => roundedScale N (y j)
    let k := factor V
    let z := Project.run A v k (Norm.oracle vs js A v t k) T
    let r := Project.request v k z.a z.b
    let D := queryMax n m
    Small D k ∧ ∀ i, Small D (r.1 i) ∧ Small D (r.2 i) ∧ Small D (v i) ∧ Small D (t i) := by
  let t := fun j => roundedScale N (y j)
  have hv := label_width (n:=n) y hN hy
  have hk := factor_bits (m:=m) V hV
  have b := Project.query_bits hv hk A (Norm.oracle vs js A (rationals y) t (factor V)) T
  have bw : Project.queryWidth (dataMax n m) (Fintype.card I) T ≤ queryMax n m :=
    query_mono hI (ht.trans (calls_max V I hV hI))
  have dw := data_query n m
  refine ⟨hk.mono dw,fun i => ⟨(b i).1.mono bw,(b i).2.mono bw,(hv i).mono dw,?_⟩⟩
  exact (scale_width hN (hp i) (hy i)).mono dw

end Cube.Fit.Bounded

