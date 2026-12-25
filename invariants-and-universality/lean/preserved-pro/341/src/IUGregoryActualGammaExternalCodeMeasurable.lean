import IUGregoryActualGammaExternalCode
import IUGregoryActualAnalyticAddressLensStock
import IUGregoryOriginalBaireStock

namespace InvariantsUniversality.GregoryFragment
open Set Function MeasureTheory
open InvariantsUniversality.OpenJoining1042.RawGuard
open scoped Classical
universe actualGammaCertU

theorem actualAnalyticGammaCode_measurable
    (index : ℕ→ForbiddenCylinder) (F : Baire→Set ForbiddenCylinder)
    (hF : ∀ b,MeasurableSet {a | b∈F a}) :
    Measurable (fun a=>actualAnalyticGammaCode index (F a)) := by
  have bits : Measurable (fun a n=>decide (index n∈F a)) := by
    apply measurable_pi_iff.mpr
    intro n
    let S : Set Baire := {a | index n∈F a}
    have same : (fun a=>decide (index n∈F a))=
        S.piecewise (fun _=>true) (fun _=>false) := by
      funext a
      by_cases h : index n∈F a
      · have hs : a∈S := h
        rw [Set.piecewise_eq_of_mem S _ _ hs]
        exact decide_eq_true h
      · have hs : a∉S := h
        rw [Set.piecewise_eq_of_notMem S _ _ hs]
        exact decide_eq_false_iff_not.mpr h
    rw [same]
    exact measurable_const.piecewise (hF (index n)) measurable_const
  exact bits.prodMk (analyticCommitmentSentence_addressCode_borel F hF)

end InvariantsUniversality.GregoryFragment
#print axioms InvariantsUniversality.GregoryFragment.actualAnalyticGammaCode_measurable
