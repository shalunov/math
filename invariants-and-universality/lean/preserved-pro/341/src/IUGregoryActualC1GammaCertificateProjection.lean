import IUGregoryActualUncountableCommitmentBaireFamily
import IUGregoryActualGammaExternalCodeMeasurable
import IUGregoryActualAnalyticSameSmallCarrier


namespace InvariantsUniversality.GregoryFragment
open Set Function MeasureTheory
open InvariantsUniversality.OpenJoining1042.RawGuard
open scoped Classical
universe actualGammaCertU

/-- No selection of a witness is needed: take the projection of the
actual joint Borel accept-relation. The soundness output may be on an
arbitrary universe; move the *same* model to its actual small even-bit
range. Completeness is the other direction of the genuine Γ witness,
not asserted by the existence of an external syntax lens. -/
theorem actualUncountableCommitmentModelSet_analytic_of_actual_Gamma_validator
    (index : ℕ→ForbiddenCylinder) (F : Baire→Set ForbiddenCylinder)
    (hF : ∀ b,MeasurableSet {a | b∈F a})
    (accept : Set (ActualAnalyticGammaCode×Baire)) (ma : MeasurableSet accept)
    (sound : ∀ a : Baire,∀ w : Baire,
      (actualAnalyticGammaCode index (F a),w)∈accept →
      ∃ (D : Type actualGammaCertU) (R : RelationTape D),
        ¬Countable D ∧ RawSatisfies R (analyticCommitmentSentence (F a)))
    (complete : ∀ a : Baire,∀ (D : Type) (R : RelationTape D),
      ¬Countable D → RawSatisfies R (analyticCommitmentSentence (F a)) →
      ∃ w : Baire,(actualAnalyticGammaCode index (F a),w)∈accept) :
    AnalyticSet (actualUncountableCommitmentModelSet F) := by
  let C : Set (Baire×Baire) := {p | (actualAnalyticGammaCode index (F p.1),p.2)∈accept}
  have mc : MeasurableSet C :=
    ma.preimage (((actualAnalyticGammaCode_measurable index F hF).comp
      measurable_fst).prodMk measurable_snd)
  have ca : AnalyticSet (Prod.fst '' C) := mc.analyticSet_image measurable_fst
  have read : Prod.fst '' C=actualUncountableCommitmentModelSet F := by
    ext a
    constructor
    · rintro ⟨⟨p,w⟩,ok,rfl⟩
      obtain ⟨D,R,large,sat⟩ := sound p w ok
      obtain ⟨_,J,_,_,same,counts⟩ := analyticCommitment_sameModel_on_exact_bitRange R (F p) sat
      exact ⟨range (modelBits R),J,fun ct=>large (counts.mp ct),same⟩
    · rintro ⟨D,R,large,sat⟩
      obtain ⟨w,hw⟩ := complete a D R large sat
      exact ⟨(a,w),hw,rfl⟩
  exact read ▸ ca

end InvariantsUniversality.GregoryFragment
#print axioms InvariantsUniversality.GregoryFragment.actualUncountableCommitmentModelSet_analytic_of_actual_Gamma_validator
