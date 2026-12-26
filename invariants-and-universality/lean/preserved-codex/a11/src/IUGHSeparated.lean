import IUGHDimension
import IUGHLF

/-! From finite Borel dimension to recurrent separated covers. The even
levels of GH.enlargement suffice for any one fixed color. -/
namespace IUA11.Recurrent
open GH Set
open scoped Classical

noncomputable def scale (r : ℕ) (b : ℕ → ℕ) (i : ℕ) : ℕ :=
  (Nat.rec (motive := fun _ => ℕ × ℕ) (4*r,4*r)
    (fun _ p => (p.2,p.1 + (4*p.1 + b p.1))) i).1

theorem scale_step (r : ℕ) (b : ℕ → ℕ) (i : ℕ) :
    scale r b (i+2) = scale r b i + (4 * scale r b i + b (scale r b i)) := rfl

theorem scale_eq (r : ℕ) (b : ℕ → ℕ) (j : ℕ) :
    scale r b j = 4*r + ∑ i ∈ Finset.range j, if i%2 = j%2 then
      4 * scale r b i + b (scale r b i) else 0 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => simp [scale]
    | 1 => simp [scale]
    | j+2 =>
      rw [scale_step,Finset.sum_range_succ, Finset.sum_range_succ,
        show (j+2)%2 = j%2 by omega,ite_eq_right (show (j+1)%2 ≠ j%2 by omega),
        ite_eq_left (Eq.refl (j%2)), add_zero,← add_assoc (4*r),← ih j (by omega)]

variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
  {G : SimpleGraph X} [G.LocallyFinite] {r : ℕ} {d : ℕ}

theorem covers (adj : MeasurableSet {p : X × X | G.Adj p.1 p.2})
    (hd : Dim G d) (hr : 1 ≤ r) :
    ∃ V : Fin (d+1) → ℕ → Set X, (∀ i n, MeasurableSet (V i n)) ∧
      (∀ n x, ∃ i, x ∈ V i n) ∧ (∀ i, Sep G r (V i)) ∧
      ∀ i n, ∃ b, Bound G (4*r) (V i n) b := by
  have h (a : ℕ) : ∃ (D : Fin (d+1) → Set X) (b : ℕ),
      (∀ i, MeasurableSet (D i)) ∧ (∀ x, ∃ i, x ∈ D i) ∧
      (1 ≤ a → ∀ i, Bound G (6*a) (D i) b) := by
    obtain ⟨D,b,m,c,p⟩ := hd (max 1 (6*a)) (by omega)
    exact ⟨D,b,m,c,fun _ i _ _ f => p i (f.mono (Subset.refl _) (by omega))⟩
  choose D b m c p using h
  let A := scale r b
  let W (i : Fin (d+1)) (n : ℕ) := D (A n) i
  have bound (i n) : Bound G (6*A n) (W i n) (b (A n)) := by
    have hA : 4*r ≤ A n := by unfold A; rw [scale_eq r b n]; omega
    exact p _ (by omega) _
  have en (i) := enlargement (A := A) (B := fun n => b (A n)) (scale_eq r b) (bound i)
  refine ⟨fun i n => U G A (W i) (2*n),?_,?_,?_,fun i n => (en i).1 (2*n)⟩
  · intro i n
    have hm := meas_U (quantLF adj) adj (A := fun _ => A) (W := fun _ => W i)
      (fun _ => measurable_const) (fun k => (m _ _).preimage measurable_snd) (2*n)
    exact hm.preimage ((measurable_const (a := (0:Par))).prodMk measurable_id)
  · intro n x
    obtain ⟨i,hi⟩ := c (A (2*n)) x
    exact ⟨i,subset_U G A (W i) (2*n) hi⟩
  · intro i n k lt x hx
    exact (en i).2 (2*n) (2*k) (by omega) (by omega) x hx

def often (V : ℕ → Set X) := {x | ∀ n : ℕ, ∃ k, n < k ∧ x ∈ V k}

omit [StandardBorelSpace X] in
theorem meas_often {V : ℕ → Set X} (hm : ∀ n, MeasurableSet (V n)) :
    MeasurableSet (often V) := by
  unfold often
  simp only [ofPred_forall,ofPred_exists,ofPred_and]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun k =>
    (MeasurableSet.const _).inter (hm k)

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem some_often (V : Fin (d+1) → ℕ → Set X) (hc : ∀ n x, ∃ i, x ∈ V i n) (x : X) :
    ∃ i, x ∈ often (V i) := by
  have h : ∃ i, {n | x ∈ V i n}.Infinite := by
    by_contra! hn
    apply (infinite_univ (α := ℕ))
    exact (finite_iUnion hn).subset fun n _ => mem_iUnion.mpr (hc n x)
  obtain ⟨i,hi⟩ := h
  exact ⟨i, fun n => by obtain ⟨k,e,g⟩ := hi.exists_gt n; exact ⟨k,g,e⟩⟩

omit [MeasurableSpace X] [StandardBorelSpace X] [G.LocallyFinite] in
theorem recurring {V : ℕ → Set X} (h : Sep G r V) {x : X} (hx : x ∈ often V) (n : ℕ) :
    ∃ k, n < k ∧ ∀ y, Near G r x y → y ∈ V k := by
  obtain ⟨j,hj,hxj⟩ := hx n
  obtain ⟨k,hk,hxk⟩ := hx j
  refine ⟨k,hj.trans hk,?_⟩
  rcases h hk hxj with yes | no
  · exact fun y d => yes y (near_mono d (by omega))
  exact (no x (near_self G _ _) hxk).elim

end IUA11.Recurrent
