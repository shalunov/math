module
public import WeightedShellCutoffs15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ContDiff Interval
namespace EAC.ResultI.Weighted15
def wallSlope (x:ℝ):ℝ:=Real.smoothTransition x-Real.smoothTransition (-x)
def absBase (x:ℝ):ℝ:=∫s in 0..x,wallSlope s
def absKernel (x:ℝ):ℝ:=deriv wallSlope x/2

theorem wallSlope_smooth:ContDiff ℝ ∞ wallSlope:=Real.smoothTransition.contDiff.sub (Real.smoothTransition.contDiff.comp contDiff_neg)
theorem wallSlope_mono:Monotone wallSlope:=fun x y h=>sub_le_sub (Real.smoothTransition.monotone h) (Real.smoothTransition.monotone (neg_le_neg h))
theorem wallSlope_lo {x:ℝ} (h:x≤ -1):wallSlope x= -1:=by simp [wallSlope,Real.smoothTransition.zero_of_nonpos (by linarith:x≤0),Real.smoothTransition.one_of_one_le (by linarith:1≤ -x)]
theorem wallSlope_hi {x:ℝ} (h:1≤x):wallSlope x=1:=by simp [wallSlope,Real.smoothTransition.one_of_one_le h,Real.smoothTransition.zero_of_nonpos (by linarith:-x≤0)]
theorem wallSlope_bound (x:ℝ):|wallSlope x|≤1:=by
  apply abs_le.mpr;constructor <;>unfold wallSlope <;>linarith [Real.smoothTransition.nonneg x,Real.smoothTransition.le_one x,Real.smoothTransition.nonneg (-x),Real.smoothTransition.le_one (-x)]
@[simp] theorem wallSlope_zero:wallSlope 0=0:=by simp [wallSlope]
theorem absBase_deriv (x:ℝ):HasDerivAt absBase (wallSlope x) x:=
  intervalIntegral.integral_hasDerivAt_right (wallSlope_smooth.continuous.intervalIntegrable 0 x) wallSlope_smooth.continuous.stronglyMeasurable.stronglyMeasurableAtFilter wallSlope_smooth.continuous.continuousAt
theorem absBase_smooth:ContDiff ℝ ∞ absBase:=by
  apply contDiff_infty_iff_deriv.mpr;exact ⟨fun x=>(absBase_deriv x).differentiableAt,(funext fun x=>(absBase_deriv x).deriv) ▸ wallSlope_smooth⟩
theorem absKernel_smooth:ContDiff ℝ ∞ absKernel:=(contDiff_infty_iff_deriv.mp wallSlope_smooth).2.div_const _
theorem absKernel_nonneg (x:ℝ):0≤absKernel x:=div_nonneg wallSlope_mono.deriv_nonneg (by norm_num)
theorem absKernel_support:HasCompactSupport absKernel:=by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=(-1:ℝ)) (b:=1));intro x hx
  by_contra out;apply hx;unfold absKernel
  rcases lt_or_ge x (-1) with lo|lo
  · have h:wallSlope=ᶠ[𝓝 x]fun _=> -1:=(eventually_lt_nhds lo).mono fun v hv=>wallSlope_lo hv.le
    rw [h.deriv_eq];simp
  · have hi:1<x:=lt_of_not_ge fun le=>out ⟨lo,le⟩
    have h:wallSlope=ᶠ[𝓝 x]fun _=>1:=(eventually_gt_nhds hi).mono fun v hv=>wallSlope_hi hv.le
    rw [h.deriv_eq];simp
theorem absKernel_integrable:Integrable absKernel volume:=absKernel_smooth.continuous.integrable_of_hasCompactSupport absKernel_support
theorem absKernel_unit:(∫y,absKernel y)=1:=by
  let g:=fun x=>wallSlope x/2
  have der (x):HasDerivAt g (absKernel x) x:=((wallSlope_smooth.differentiable (by simp) x).hasDerivAt.div_const 2)
  have neg:Tendsto g atBot (𝓝 ((-1:ℝ)/2)):=tendsto_const_nhds.congr' ((eventually_le_atBot (-1:ℝ)).mono fun x hx=>by simp [g,wallSlope_lo hx])
  have pos:Tendsto g atTop (𝓝 ((1:ℝ)/2)):=tendsto_const_nhds.congr' ((eventually_ge_atTop (1:ℝ)).mono fun x hx=>by simp [g,wallSlope_hi hx])
  rw [integral_of_hasDerivAt_of_tendsto der absKernel_integrable neg pos];norm_num
end EAC.ResultI.Weighted15
end
