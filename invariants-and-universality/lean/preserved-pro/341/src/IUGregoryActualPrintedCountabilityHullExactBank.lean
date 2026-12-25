import IUGregoryActualAnalyticEnumerationClosedBank
import IUGregoryActualLiteralBorelHullReflection

namespace InvariantsUniversality.GregoryFragment
open Set Function MeasureTheory EastonGround
open InvariantsUniversality.GregoryCollapse InvariantsUniversality.HomogeneousHost
open InvariantsUniversality.OpenJoining1042.RawGuard
open scoped Classical

/-- Exact countability hull for the same original, supplied closed
code. The separately printed assertion of code-independence is not
assumed or concluded here. -/
theorem actual_countability_hull_same_closed_code
    (A : Set ValueList) (F : Set ForbiddenCylinder)
    (readA : ∀ q,q∈A↔∃ w,AvoidsForbidden F q w)
    (e : ℕ→ForbiddenCylinder) (onto : Surjective e)
    (safe : ∀ (S : Set Cantor) [Infinite S],
      CollapseCondition.potentialProjectionValue (Subtype.val : S→Cantor) e F=⊤→S.Countable)
    (gamma : AnalyticSet (actualUncountableCommitmentModelSet (originalComparisonBank F))) :
    ∃ b : EnumerationTest,
      MeasurableSet {q | b.eval q} ∧ A⊆{q | b.eval q} ∧
      ∀ (S : Set Cantor) [Infinite S],
        enumerationBooleanValue (CollapseCondition.groundBitEvent (Subtype.val : S→Cantor)) b=⊤→
          S.Countable := by
  obtain ⟨b,contains,bound⟩ :=
    actual_literal_borel_hull_from_analytic_commitment_models F e onto safe gamma
  exact ⟨b,EnumerationTest.eval_borel b,fun q h=>contains q ((readA q).mp h),bound⟩

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.actual_countability_hull_same_closed_code
