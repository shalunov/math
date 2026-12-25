import IUGregoryActualFiniteInjectiveCollapse
import IUGregoryActualEnumerationReadTop

namespace InvariantsUniversality.GregoryCollapse.CollapseCondition
open Set Function EastonGround
open InvariantsUniversality.GregoryFragment InvariantsUniversality.HomogeneousHost
open scoped Classical
universe groundBorelCodeU
variable {D : Type groundBorelCodeU} [Infinite D]

theorem groundRead_of_slot (g : D→Cantor)
    (R : BooleanRead (PosetRO (CollapseCondition D))) (i : ℕ) (a : D)
    (ha : slotEvent i a∈R.yes) :
    booleanReadEnumeration R (groundBitEvent g) i=g a := by
  funext k
  change decide (groundBitEvent g i k∈R.yes)=g a k
  cases e : g a k
  · apply decide_eq_false_iff_not.mpr
    intro yes
    have disj : Disjoint (slotEvent i a) (groundBitEvent g i k) := by
      apply disjoint_iff_inf_le.mpr
      rw [groundBitEvent,inf_iSup_eq]
      apply iSup_le
      intro b
      have hne : a≠b.val := by
        intro eq
        have h : g a k=true := by rw [eq]; exact b.property
        exact Bool.false_ne_true (e.symm.trans h)
      exact disjoint_iff_inf_le.mp ((slotEvents_partition i).2 a b.val hne)
    exact R.zero ((disjoint_iff.mp disj) ▸ R.meet ha yes)
  · apply decide_eq_true_eq.mpr
    have h : slotEvent i a≤groundBitEvent g i k :=
      le_iSup_of_le (⟨a,e⟩ : {d : D // g d k=true}) le_rfl
    exact R.up ha h

end InvariantsUniversality.GregoryCollapse.CollapseCondition

#print axioms InvariantsUniversality.GregoryCollapse.CollapseCondition.groundRead_of_slot
