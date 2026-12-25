import IUGregoryActualLiteralBorelHullReflection
import IUGregoryActualC1GammaCertificateProjection


namespace InvariantsUniversality.GregoryFragment
open Set Function MeasureTheory EastonGround
open InvariantsUniversality.GregoryCollapse InvariantsUniversality.HomogeneousHost
open InvariantsUniversality.OpenJoining1042.RawGuard
open scoped Classical
universe fixedHullGammaU

/-- The fixed-code hull receives the Γ bridge at its actual interface.
The certificate relation is joint Borel in the literal original
closed-comparison input. Its two proof obligations are exactly sound
and complete certification of large models of the original σ; it is
not a supplied hull, selection, or validator implementation. -/
theorem actual_literal_fixedHull_of_Gamma_certificate
    (F : Set ForbiddenCylinder) (index : ℕ→ForbiddenCylinder) (onto : Surjective index)
    (safeOriginal : ∀ (S : Set Cantor) [Infinite S],
      CollapseCondition.potentialProjectionValue (Subtype.val : S→Cantor) index F=⊤ →
      S.Countable)
    (accept : Set (ActualAnalyticGammaCode×Baire)) (ma : MeasurableSet accept)
    (sound : ∀ a w : Baire,
      (actualAnalyticGammaCode index (originalComparisonBank F a),w)∈accept →
      ∃ (D : Type fixedHullGammaU) (R : RelationTape D),
        ¬ Countable D ∧ RawSatisfies R (analyticCommitmentSentence (originalComparisonBank F a)))
    (complete : ∀ a : Baire,∀ (D : Type) (R : RelationTape D),
      ¬ Countable D → RawSatisfies R (analyticCommitmentSentence (originalComparisonBank F a)) →
      ∃ w : Baire,(actualAnalyticGammaCode index (originalComparisonBank F a),w)∈accept) :
    ∃ b : EnumerationTest,
      (∀ q,(∃ w,AvoidsForbidden F q w)→b.eval q) ∧
      ∀ (S : Set Cantor) [Infinite S],
        enumerationBooleanValue (CollapseCondition.groundBitEvent (Subtype.val : S→Cantor)) b=⊤ →
          S.Countable := by
  have modelAnalytic := actualUncountableCommitmentModelSet_analytic_of_actual_Gamma_validator
    index (originalComparisonBank F)
    (fun b=>(originalComparisonBank_mem_open F b).measurableSet) accept ma sound complete
  exact actual_literal_borel_hull_from_analytic_commitment_models F index onto safeOriginal modelAnalytic

end InvariantsUniversality.GregoryFragment
#print axioms InvariantsUniversality.GregoryFragment.actual_literal_fixedHull_of_Gamma_certificate
