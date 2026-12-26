import IU254DoubledSlot

open Set Function Filter TopologicalSpace
open scoped Topology

namespace InvariantsUniversality.LeastSupports.IdealField

/-- The kth output coordinate has stabilized after k+1 steps. On each
cell separately, its first differing input bit is read at that step's
mark, which is untouched by every subsequent translation. -/
theorem cell_limit {L : Type} (e : ℕ ≃ (L × ℕ) × ℕ)
    (v : ℕ → CellBase L → CellBase L) (s : ℕ → SlotIndex L) (m : ℕ → ℕ)
    (d : Parameters L) (h0 : ∀ x, v 0 x = d.1)
    (hstep : ∀ n x i k, v (n+1) x i k = Bool.xor (v n x i k)
      (if x (e n).1 (e n).2 then slotShift (s n) d.2 i k else false))
    (hc : ∀ n, (s n).1 = (e n).1) (ht : ∀ n, n ≤ (s n).2.1)
    (hmark : ∀ n, slotShift (s n) d.2 (s n).1 (m n) = true)
    (hlater : ∀ n k, n < k → m n < (s k).2.1) :
    ∃ r : CellBase L → CellBase L, Continuous r ∧ Injective r ∧
      (∀ x y i, r x i = r y i ↔ x i = y i) ∧
      ∀ x, Tendsto (fun n => v n x) atTop (𝓝 (r x)) := by
  classical
  let r (x : CellBase L) (i : L × ℕ) (k : ℕ) := v (k+1) x i k
  have stable (x : CellBase L) (i : L × ℕ) (k N : ℕ)
      (ha : ∀ j ≥ N, k < (s j).2.1) (n : ℕ) (hn : N ≤ n) :
      v n x i k = v N x i k := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      rw [hstep,slotShift_outside _ _ _ _ (Or.inr (ha j hj)),ite_self,Bool.xor_false,ih]
  have fixed (x : CellBase L) (i : L × ℕ) (k n : ℕ) (hn : k < n) :
      v n x i k = r x i k :=
    stable x i k (k+1) (fun j hj => lt_of_lt_of_le (show k < j from hj) (ht j)) n hn
  have marked (x : CellBase L) (i : L × ℕ) (n : ℕ) :
      v (n+1) x i (m n) = r x i (m n) := by
    let j := max (n+1) (m n+1)
    exact (stable x i (m n) (n+1) (hlater n) j (le_max_left _ _)).symm.trans
      (fixed x i (m n) j (le_max_right (n+1) (m n+1)))
  have agree (x y : CellBase L) (i : L × ℕ) (N : ℕ)
      (h : ∀ n < N, (e n).1 = i → x i (e n).2 = y i (e n).2) :
      v N x i = v N y i := by
    induction N with
    | zero => rw [h0,h0]
    | succ n ih =>
      funext k
      rw [hstep,hstep,ih (fun j hj => h j (Nat.lt_succ_of_lt hj))]
      by_cases hi : (e n).1 = i
      · rw [hi,h n (Nat.lt_succ_self n) hi]
      · have hne : i ≠ (s n).1 := fun he => hi ((hc n).symm.trans he.symm)
        rw [slotShift_outside _ _ _ _ (Or.inl hne),ite_self,ite_self]
  have cells (x y : CellBase L) (i : L × ℕ) : r x i = r y i ↔ x i = y i := by
    constructor
    · intro he
      by_contra hne
      have hex : ∃ n : ℕ, (e n).1 = i ∧ x i (e n).2 ≠ y i (e n).2 := by
        obtain ⟨k,hk⟩ := Function.ne_iff.1 hne
        obtain ⟨n,hn⟩ := e.surjective (i,k)
        exact ⟨n,by rw [hn]; exact ⟨rfl,hk⟩⟩
      let n := Nat.find hex
      obtain ⟨hi,hd⟩ := (show (e n).1 = i ∧ x i (e n).2 ≠ y i (e n).2 from Nat.find_spec hex)
      have prev := agree x y i n fun j hj hj' => by
        by_contra h
        exact Nat.find_min hex hj ⟨hj',h⟩
      have bit : slotShift (s n) d.2 i (m n) = true := by
        rw [← hi,← hc n]
        exact hmark n
      have hh := congrFun he (m n)
      rw [← marked,← marked,hstep,hstep,prev,hi,bit] at hh
      have cancel (a b c : Bool) (h : Bool.xor a (if b then true else false) =
          Bool.xor a (if c then true else false)) : b = c := by
        cases a <;> cases b <;> cases c <;> first | rfl | contradiction
      exact hd (cancel _ _ _ hh)
    · intro he
      funext k
      exact congrFun (agree x y i (k+1) (fun n _ _ => congrFun he (e n).2)) k
  have cv (i : L × ℕ) (k n : ℕ) : Continuous (fun x => v n x i k) := by
    induction n with
    | zero =>
      simp only [h0]
      exact continuous_const
    | succ n ih =>
      have cb : Continuous (fun x : CellBase L => x (e n).1 (e n).2) :=
        (continuous_apply _).comp (continuous_apply _)
      have cu : Continuous (fun p : Bool × Bool =>
          Bool.xor p.1 (if p.2 then slotShift (s n) d.2 i k else false)) :=
        continuous_of_discreteTopology
      simp only [hstep]
      exact cu.comp (ih.prodMk cb)
  refine ⟨r,continuous_pi fun i => continuous_pi fun k => cv i k (k+1),?_,cells,?_⟩
  · exact fun x y h => funext fun i => (cells x y i).1 (congrFun h i)
  · intro x
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun k => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (k+1)] with n hn
    exact (fixed x i k n hn).symm

#print axioms cell_limit

end InvariantsUniversality.LeastSupports.IdealField
