module
public import ProjectiveEndsTensor15
public import Mathlib.Analysis.Asymptotics.Lemmas
@[expose] public section
noncomputable section
open Set Polynomial Complex Filter Topology
namespace EAC.ResultI.Pivot15.Ends
/-- Multiplying by the square of a discriminant removes every bounded
branch ambiguity at multiple-root points. No continuity or choice of
a value at an exceptional point is used. -/
theorem clear_discriminant (g f:ℂ→ℂ) (hg:Differentiable ℂ g)
    (hf:∀z,g z≠0→DifferentiableAt ℂ f z)
    (bound:∀z,∃C:ℝ,∀ᶠ y in 𝓝 z,‖f y‖≤C):
    Differentiable ℂ (fun z=>g z^2*f z):=by
  intro z
  by_cases nz:g z≠0
  · exact ((hg.differentiableAt.pow 2).mul (hf z nz))
  have zero:g z=0:=not_not.mp nz
  apply (show HasDerivAt (fun z=>g z^2*f z) (0:ℂ) z from ?_).differentiableAt
  rw [hasDerivAt_iff_tendsto_slope]
  have inner:Tendsto (fun y=>g y*f y) (𝓝[≠] z) (𝓝 0):=by
    have h0:Tendsto g (𝓝[≠] z) (𝓝 0):=zero ▸ (hg.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    obtain ⟨M,hm⟩:=bound z
    exact NormedField.tendsto_zero_smul_of_tendsto_zero_of_bounded h0 ⟨M, hm.filter_mono nhdsWithin_le_nhds⟩
  have outer:=hasDerivAt_iff_tendsto_slope.mp (hg z).hasDerivAt
  rw [slope_fun_def_field] at outer
  simpa only [slope_fun_def_field,zero,zero_pow (by decide : 2≠0),zero_mul,sub_zero,mul_zero] using
    (show Tendsto (fun y=>(g y-g z)/(y-z)*(g y*f y)) (𝓝[≠] z) (𝓝 (deriv g z*0)) from outer.mul inner).congr
      (show ∀y:ℂ,(g y-g z)/(y-z)*(g y*f y)=g y^2*f y/(y-z) from fun y=>by rw [zero,sub_zero];ring)

end EAC.ResultI.Pivot15.Ends
end
