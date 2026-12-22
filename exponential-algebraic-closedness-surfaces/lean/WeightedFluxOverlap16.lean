module
public import WeightedDiscTest16
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.MeasureTheory.Function.Jacobian
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory Complex
open scoped Classical ENNReal ComplexConjugate
namespace EAC.ResultI.Weighted15.Divisor16
theorem flux_pullback {χ:ℂ→ℝ}{g h:ℂ→ℂ}{z:ℂ}(ch:DifferentiableAt ℝ χ (h z))
    (ag:DifferentiableAt ℂ g (h z))(ah:DifferentiableAt ℂ h z):
    testFlux (χ ∘ h) (g ∘ h) z=‖deriv h z‖^2*testFlux χ g (h z):=by
  have fd:=ah.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  rw [testFlux,testFlux,fderiv_comp z ch (ah.restrictScalars ℝ),ContinuousLinearMap.comp_apply,fd.fderiv,
     logDeriv_comp ag ah,map_mul]
  change (fderiv ℝ χ (h z)) ((conj (logDeriv g (h z))*conj (deriv h z))*deriv h z)=_
  rw [mul_assoc,Complex.conj_mul',mul_comm (conj _),←Complex.ofReal_pow,←Complex.real_smul,map_smul]
  rfl
theorem normalized_jac {h:ℂ→ℂ}{z:ℂ}(ah:DifferentiableAt ℂ h z):
    |(fderiv ℝ h z).det|=‖deriv h z‖^2:=by
  rw [ah.fderiv_restrictScalars ℝ]
  change |LinearMap.det ((fderiv ℂ h z).toLinearMap.restrictScalars ℝ)|=_
  rw [LinearMap.det_restrictScalars,Algebra.norm_complex_apply,Complex.normSq_eq_norm_sq,abs_of_nonneg (sq_nonneg _),LinearMap.det_ring]
  rfl
/-- Overlap law for the signed true flux, including absolute integrability.
It applies on measurable partial overlaps, including chart disjointizations. -/
theorem flux_overlap {χ:ℂ→ℝ}{g h:ℂ→ℂ}{S:Set ℂ}(ms:MeasurableSet S)(inj:InjOn h S)
    (ch:∀x∈h '' S,DifferentiableAt ℝ χ x)(ag:∀x∈h '' S,DifferentiableAt ℂ g x)(ah:∀z∈S,DifferentiableAt ℂ h z):
    (IntegrableOn (testFlux χ g) (h '' S) ↔IntegrableOn (testFlux (χ ∘ h) (g ∘ h)) S) ∧
      (∫w in h '' S,testFlux χ g w)=(∫z in S,testFlux (χ ∘ h) (g ∘ h) z):=by
  have d(z)(sz:z∈S):HasFDerivWithinAt h (fderiv ℝ h z) S z:=(ah z sz).restrictScalars ℝ|>.hasFDerivAt.hasFDerivWithinAt
  have eq:(fun z=>|(fderiv ℝ h z).det| • testFlux χ g (h z)) =ᵐ[volume.restrict S] testFlux (χ ∘ h) (g ∘ h):=by
    filter_upwards [self_mem_ae_restrict ms] with z hz
    rw [normalized_jac (ah z hz),flux_pullback (ch _ (mem_image_of_mem h hz)) (ag _ (mem_image_of_mem h hz)) (ah z hz)];rfl
  exact ⟨(integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume ms d inj _).trans (integrable_congr eq),
    (integral_image_eq_integral_abs_det_fderiv_smul volume ms d inj _).trans (integral_congr_ae eq)⟩
end EAC.ResultI.Weighted15.Divisor16
end
