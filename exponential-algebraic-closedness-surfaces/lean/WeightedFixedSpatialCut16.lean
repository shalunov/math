module
public import WeightedMeasuredDarg16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
open EACJensen16.Raw16
def clockTail : Vec 3→L[ℝ]Plane:=(ContinuousLinearMap.proj (R:=ℝ) (i:=1)).prod (ContinuousLinearMap.proj (R:=ℝ) (i:=2))
theorem fixed_test {χ:Plane→ℝ}(sc:ContDiff ℝ 2 χ)(hc:HasCompactSupport χ):
    ∃f:Vec 3→ℝ,ContDiff ℝ 2 f∧(∀t:ℂ,onClock f t=χ)∧∃k:ℝ,0≤k∧∀z,‖fderiv ℝ f z‖≤k:=by
  let f:=χ∘clockTail
  obtain ⟨k,bd⟩:=(hc.fderiv ℝ).exists_bound_of_continuous (sc.continuous_fderiv (by decide))
  refine ⟨f,sc.comp clockTail.contDiff,fun _=>rfl,max k 0*‖clockTail‖,by positivity,?_⟩
  intro z;rw [show f=χ∘clockTail from rfl,fderiv_comp _ (sc.differentiable (by decide) _) clockTail.differentiableAt,clockTail.fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le ..).trans (mul_le_mul_of_nonneg_right ((bd _).trans (le_max_left ..)) (norm_nonneg _))
end EAC.ResultI.Weighted15.Divisor16
end
