import IUGregoryActualLargeCommitmentModelGroundSupport
import IUGregoryOriginalBaireStock
import Mathlib.MeasureTheory.Constructions.Polish.Basic

namespace InvariantsUniversality.GregoryFragment
open Set Function MeasureTheory EastonGround
open InvariantsUniversality.GregoryCollapse
open InvariantsUniversality.OpenJoining1042.RawGuard
open scoped Classical

def actualUncountableCommitmentModelSet (F : Baire→Set ForbiddenCylinder) : Set Baire :=
  {a | ∃ (D : Type) (R : RelationTape D), ¬Countable D ∧
    RawSatisfies R (analyticCommitmentSentence (F a))}

def badMapSources (e : ℕ→ForbiddenCylinder) (mapBank : Baire→Set ForbiddenCylinder) :
    Set Baire :=
  {a | ∃ (S : Set Cantor) (_ : Infinite S), ¬ S.Countable ∧
    CollapseCondition.potentialProjectionValue (Subtype.val : S→Cantor) e (mapBank a)=⊤}


theorem actualUncountableCommitmentModelSet_eq_badMapSources
    (e : ℕ→ForbiddenCylinder) (onto : Surjective e) (F : Baire→Set ForbiddenCylinder) :
    actualUncountableCommitmentModelSet F=badMapSources e F := by
  ext a
  exact original_large_commitment_model_iff_actual_ground_collapse (F a) e onto

/-- Analyticity of the actual large-model relation supplies exactly the
bad-source parameterization needed by the printed safe fixed-tree
argument, including its empty case. No choice of selector made here. -/
theorem actual_badMapSources_parametrized_of_Gamma_analytic
    (e : ℕ→ForbiddenCylinder) (onto : Surjective e) (F : Baire→Set ForbiddenCylinder)
    (gamma : AnalyticSet (actualUncountableCommitmentModelSet F)) :
    badMapSources e F=∅ ∨ ∃ f : Baire→Baire,Continuous f ∧ range f=badMapSources e F := by
  rw [actualUncountableCommitmentModelSet_eq_badMapSources e onto F, AnalyticSet] at gamma
  exact gamma

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.actual_badMapSources_parametrized_of_Gamma_analytic
