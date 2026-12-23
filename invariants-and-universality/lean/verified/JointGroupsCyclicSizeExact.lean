module
public import JointGroupsCyclicFormExact
public import Mathlib.SetTheory.Cardinal.Finsupp
public import Mathlib.Data.Finsupp.ToDFinsupp

@[expose] public section
open scoped Cardinal DirectSum
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem intCyclic_countable (n : ℕ) : Countable (IntCyclic n) :=
  (QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (n : ℤ))).countable

theorem cyclicSum_card_le {I : Type u} (n : I → ℕ) {b : Cardinal.{u}}
    (hb : ℵ₀ ≤ b) (hI : Cardinal.mk I ≤ b) : Cardinal.mk (⨁ i, IntCyclic (n i)) ≤ b := by
  classical
  let f (i : I) : IntCyclic (n i) ↪ ℕ :=
    let _ := intCyclic_countable (n i)
    Classical.choice ((Cardinal.le_def _ _).mp
      (Cardinal.mk_le_aleph0.trans_eq Cardinal.mk_nat.symm))
  let g (i : I) (x : IntCyclic (n i)) : ℤ := (f i x : ℤ) - (f i 0 : ℤ)
  have hg0 (i : I) : g i 0 = 0 := by simp [g]
  have hgi (i : I) : Function.Injective (g i) := by
    intro x y h
    apply (f i).injective
    exact Int.ofNat_inj.mp (sub_left_inj.mp h)
  let E : I ↪ b.ord.ToType := Classical.choice
    ((Cardinal.le_def _ _).mp (hI.trans_eq (Cardinal.mk_ord_toType _).symm))
  have hE : Infinite b.ord.ToType :=
    Cardinal.infinite_iff.mpr ((Cardinal.mk_ord_toType b).symm ▸ hb)
  have hcard : Cardinal.mk (b.ord.ToType →₀ ℤ) = b := by
    rw [Cardinal.mk_finsupp_lift_of_infinite,Cardinal.lift_id',Cardinal.mk_ord_toType,
      Cardinal.mk_int,Cardinal.lift_aleph0,max_eq_left hb]
  exact (Cardinal.mk_le_of_injective
    ((Finsupp.embDomain_injective E).comp (finsuppEquivDFinsupp.symm.injective.comp
      ((DFinsupp.mapRange_injective g hg0).mpr hgi)))).trans_eq hcard

#print axioms cyclicSum_card_le
end
end IU.Root.Ch17.JointGroups
