import IUGregoryActualPrintedCountabilityHullCore
import IUGregoryActualClosedCodeCarrierAndRosterNaturality

namespace InvariantsUniversality.GregoryFragment
open Set Function MeasureTheory EastonGround
open InvariantsUniversality.GregoryCollapse InvariantsUniversality.HomogeneousHost
open InvariantsUniversality.OpenJoining1042.RawGuard
open scoped Classical

/-- The no-large-potential property is independent of the choice of
actual closed presentation of A on the injective host, even with
different onto row rosters. The produced Borel hull need not be
canonical. No absoluteness claim for unrelated analytic relations. -/
theorem actual_printed_countabilityHull_safe_independent_of_closed_presentation
    (A : Set ValueList) (F G : Set ForbiddenCylinder) (e d : ℕ→ForbiddenCylinder)
    (onE : Surjective e) (onD : Surjective d)
    (repF : ∀ q : ValueList,Injective q→(q∈A↔∃ w,AvoidsForbidden F q w))
    (repG : ∀ q : ValueList,Injective q→(q∈A↔∃ w,AvoidsForbidden G q w)) :
    (∀ (S : Set Cantor) [Infinite S],CollapseCondition.potentialProjectionValue
      (Subtype.val : S→Cantor) e F=⊤→S.Countable) ↔
    (∀ (S : Set Cantor) [Infinite S],CollapseCondition.potentialProjectionValue
      (Subtype.val : S→Cantor) d G=⊤→S.Countable) := by
  have eq (S : Set Cantor) [Infinite S] :
      CollapseCondition.potentialProjectionValue (Subtype.val : S→Cantor) e F =
        CollapseCondition.potentialProjectionValue (Subtype.val : S→Cantor) d G :=
    CollapseCondition.actual_projection_independent_of_closed_bank_and_row_order e onE F G e d
      (fun b _=>onE b) (fun b _=>onD b) (fun q h=>(repF q h).symm.trans (repG q h)) S
  exact ⟨fun a S _ h=>a S ((eq S).symm ▸ h),fun a S _ h=>a S ((eq S) ▸ h)⟩

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.actual_printed_countabilityHull_safe_independent_of_closed_presentation
