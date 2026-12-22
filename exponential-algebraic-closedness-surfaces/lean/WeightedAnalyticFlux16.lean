module
public import WeightedPointFlux16
@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set Metric Real ComplexConjugate
namespace EAC.ResultI.Weighted15.Divisor16
theorem dir_zero {h:ℂ→ℝ}(sc:ContDiff ℝ 1 h)(ss:HasCompactSupport h)(v:ℂ):
    Integrable (fun z=>fderiv ℝ h z v) ∧ (∫z,fderiv ℝ h z v)=0:=by
  have ii:Integrable (fun z=>fderiv ℝ h z v):=((sc.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y:=v))).integrable_of_hasCompactSupport (ss.fderiv_apply ℝ v)
  refine ⟨ii,?_⟩
  have eq:=integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ:=volume) (f:=fun _:ℂ=>(1:ℝ)) (g:=h) (v:=v)
      (by simp) (by simpa using ii) (by simpa using sc.continuous.integrable_of_hasCompactSupport ss)
      (fun _ _=>differentiableAt_const _) (fun z _=>sc.differentiable one_ne_zero z)
  simpa using eq
theorem local_test_mul {χ h:ℂ→ℝ}(sc:ContDiff ℝ 1 χ)(reg:∀z∈tsupport χ,ContDiffAt ℝ 1 h z):
    ContDiff ℝ 1 (χ*h):=by
  apply contDiff_iff_contDiffAt.mpr
  intro z;by_cases hz:z∈tsupport χ
  · exact sc.contDiffAt.mul (reg z hz)
  · have ez:∀ᶠw in 𝓝 z,χ w=0:=by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hz] with w hw;exact image_eq_zero_of_notMem_tsupport hw
    apply (contDiffAt_const (c:=0)).congr_of_eventuallyEq
    filter_upwards [ez] with w hw;simp [hw]
/-- The conjugate of a holomorphic field is divergence-free on the
support of the test. No extension of the field off that support is required. -/
theorem analytic_flux {χ:ℂ→ℝ}{g:ℂ→ℂ}(sc:ContDiff ℝ 1 χ)(ss:HasCompactSupport χ)
    (an:AnalyticOnNhd ℂ g (tsupport χ)):
    Integrable (fun z=>fderiv ℝ χ z (conj (g z))) ∧ (∫z,fderiv ℝ χ z (conj (g z)))=0:=by
  let R:ℂ→ℝ:=fun z=>(g z).re
  let J:ℂ→ℝ:=fun z=>(g z).im
  have sr:=local_test_mul (h:=R) sc (fun z hz=>Complex.reCLM.contDiff.contDiffAt.comp z ((an z hz).contDiffAt.restrict_scalars ℝ))
  have sj:=local_test_mul (h:=J) sc (fun z hz=>Complex.imCLM.contDiff.contDiffAt.comp z ((an z hz).contDiffAt.restrict_scalars ℝ))
  have rr:=dir_zero sr ss.mul_right 1
  have jj:=dir_zero sj ss.mul_right Complex.I
  have ee(z):fderiv ℝ (χ*R) z 1 - fderiv ℝ (χ*J) z Complex.I = fderiv ℝ χ z (conj (g z)):=by
    by_cases hz:z∈tsupport χ
    · have dg:=((an z hz).differentiableAt.hasDerivAt.hasFDerivAt).restrictScalars ℝ
      have dr:=Complex.reCLM.hasFDerivAt.comp z dg
      have dj:=Complex.imCLM.hasFDerivAt.comp z dg
      have er:(fderiv ℝ R z) 1=(deriv g z).re:=by rw [show fderiv ℝ R z=_ from dr.fderiv];simp
      have ej:(fderiv ℝ J z) Complex.I=(deriv g z).re:=by rw [show fderiv ℝ J z=_ from dj.fderiv];simp
      have hv:conj (g z) = (g z).re • (1:ℂ) - (g z).im • Complex.I:=by apply Complex.ext <;> simp
      rw [fderiv_mul (sc.differentiable one_ne_zero z) (show DifferentiableAt ℝ R z from dr.differentiableAt),fderiv_mul (sc.differentiable one_ne_zero z) (show DifferentiableAt ℝ J z from dj.differentiableAt),hv]
      rw [map_sub,map_smul,map_smul];simp [er,ej,R,J]
    · have prodout (k:ℂ→ℝ):z∉tsupport (χ*k):=fun p=>hz (tsupport_mul_subset_left p)
      rw [fderiv_of_notMem_tsupport ℝ (prodout R),fderiv_of_notMem_tsupport ℝ (prodout J),fderiv_of_notMem_tsupport ℝ hz];simp
  constructor
  · exact (rr.1.sub jj.1).congr (ae_of_all _ ee)
  · simp_rw [←ee];rw [integral_sub rr.1 jj.1,rr.2,jj.2,sub_zero]
end EAC.ResultI.Weighted15.Divisor16
end
