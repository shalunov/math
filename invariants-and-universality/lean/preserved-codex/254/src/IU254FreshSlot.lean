import IU254TargetRefinement
import Mathlib.Topology.Bases
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Compactness.Compact

open Set TopologicalSpace Function

namespace InvariantsUniversality.LeastSupports.IdealField

/-- A cell is a column and a row. The slot index adds the first bit
of the permitted tail and a repetition number. -/
abbrev CellBase (J : Type*) := (J × ℕ) → ℕ → Bool
abbrev SlotIndex (J : Type*) := (J × ℕ) × ℕ × ℕ
abbrev SlotProduct (J : Type*) := SlotIndex J → ℕ → Bool

variable {J : Type*}

/-- Place the unrestricted bits of this factor in its own cell and
tail, leaving every other bit unchanged under translation by xor. -/
noncomputable def slotShift (p : SlotIndex J) (u : SlotProduct J) : CellBase J := by
  classical
  exact fun i k => if i = p.1 ∧ p.2.1 ≤ k then u p (k - p.2.1) else false

theorem slotShift_outside (p : SlotIndex J) (u : SlotProduct J) (i : J × ℕ) (k : ℕ)
    (h : i ≠ p.1 ∨ k < p.2.1) : slotShift p u i k = false := by
  unfold slotShift
  exact ite_eq_right (fun he => h.elim (fun hi => hi he.1) (fun hk => hk.not_ge he.2))

theorem slotShift_tail (p : SlotIndex J) (u : SlotProduct J) (k : ℕ) :
    slotShift p u p.1 (p.2.1 + k) = u p k := by
  unfold slotShift
  rw [ite_eq_left ⟨rfl,Nat.le_add_right _ _⟩,Nat.add_sub_cancel_left]

theorem continuous_slotShift (p : SlotIndex J) : Continuous (slotShift p) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro k
  by_cases h : i = p.1 ∧ p.2.1 ≤ k
  · simp only [slotShift,ite_eq_left h]
    exact (continuous_apply _).comp (continuous_apply p)
  · simp only [slotShift,ite_eq_right h]
    exact continuous_const

/-- Projection onto one factor is open. In its image any basic
neighborhood leaves a bit free, so the factor can be made nonzero. -/
theorem slot_nonzero_dense (p : SlotIndex J) (U : Set (CellBase J × SlotProduct J))
    (hU : IsOpen U) (hNE : U.Nonempty) :
    ∃ d ∈ U, ∃ k, slotShift p d.2 p.1 k = true := by
  let π (d : CellBase J × SlotProduct J) := d.2 p
  have ho : IsOpenMap π :=
    (isOpenMap_eval (X := fun _ : SlotIndex J => ℕ → Bool) p).comp isOpenMap_snd
  obtain ⟨x,hx⟩ := hNE.image π
  obtain ⟨_,⟨A,F,_,rfl⟩,hxF,hsub⟩ :=
    (isTopologicalBasis_pi (fun _ : ℕ => isTopologicalBasis_singletons Bool)).mem_nhds_iff.1
      ((ho U hU).mem_nhds hx)
  obtain ⟨k,hk⟩ := F.exists_notMem
  let y (j : ℕ) := if j = k then true else x j
  have hy : y ∈ π '' U := by
    apply hsub
    intro j hj
    have hn : j ≠ k := fun e => hk (e ▸ hj)
    exact (show y j = x j from ite_eq_right hn).symm ▸ hxF j hj
  obtain ⟨d,hd,he⟩ := hy
  refine ⟨d,hd,p.2.1 + k,?_⟩
  rw [slotShift_tail]
  exact (congrFun he k).trans (ite_eq_left rfl)

/-- A single true bit marks the translation and distinguishes every
base point in the patch from every translated point in it. -/
theorem mark_slot_and_separate (p : SlotIndex J) {U : Set (CellBase J × SlotProduct J)}
    (hU : IsOpen U) (hNE : U.Nonempty) :
    ∃ C : Set (CellBase J × SlotProduct J), IsClopen C ∧ C.Nonempty ∧ C ⊆ U ∧
      ∃ k ≥ p.2.1, (∀ d ∈ C, slotShift p d.2 p.1 k = true) ∧
        ∀ d ∈ C, ∀ e ∈ C, d.1 p.1 k ≠ Bool.xor (e.1 p.1 k) (slotShift p e.2 p.1 k) := by
  let _ : TotallyDisconnectedSpace (ℕ → Bool) :=
    Pi.totallyDisconnectedSpace (β := fun _ : ℕ => Bool)
  let _ : TotallyDisconnectedSpace (CellBase J) :=
    Pi.totallyDisconnectedSpace (β := fun _ : J × ℕ => ℕ → Bool)
  let _ : TotallyDisconnectedSpace (SlotProduct J) :=
    Pi.totallyDisconnectedSpace (β := fun _ : SlotIndex J => ℕ → Bool)
  obtain ⟨C,hC,hne,hsub,k,hmark,hsep⟩ :=
    mark_and_separate hU hNE (fun d => slotShift p d.2 p.1) (fun d => d.1 p.1)
      ((continuous_apply p.1).comp ((continuous_slotShift p).comp continuous_snd))
      ((continuous_apply p.1).comp continuous_fst) (slot_nonzero_dense p)
  refine ⟨C,hC,hne,hsub,k,?_,hmark,hsep⟩
  obtain ⟨d,hd⟩ := hne
  exact le_of_not_gt fun hk =>
    Bool.false_ne_true ((slotShift_outside p d.2 p.1 k (Or.inr hk)).symm.trans (hmark d hd))

/-- At any prescribed tail, choose a repetition unused by all finitely
many previous slots and perform the marking inside the given base. -/
theorem choose_fresh_slot (i : J × ℕ) (tail : ℕ) (used : Finset (SlotIndex J))
    {U : Set (CellBase J × SlotProduct J)} (hU : IsOpen U) (hNE : U.Nonempty) :
    ∃ m : ℕ, (i,tail,m) ∉ used ∧ ∃ C : Set (CellBase J × SlotProduct J),
      IsClopen C ∧ C.Nonempty ∧ C ⊆ U ∧ ∃ k ≥ tail,
        (∀ d ∈ C, slotShift (i,tail,m) d.2 i k = true) ∧
        ∀ d ∈ C, ∀ e ∈ C, d.1 i k ≠ Bool.xor (e.1 i k) (slotShift (i,tail,m) e.2 i k) := by
  obtain ⟨m,hm⟩ := (used.finite_toSet.image (fun p => p.2.2)).exists_notMem
  exact ⟨m,fun h => hm ⟨(i,tail,m),h,rfl⟩,mark_slot_and_separate (i,tail,m) hU hNE⟩

#print axioms slotShift_outside
#print axioms slotShift_tail
#print axioms continuous_slotShift
#print axioms slot_nonzero_dense
#print axioms mark_slot_and_separate
#print axioms choose_fresh_slot

end InvariantsUniversality.LeastSupports.IdealField
