module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module MeasureTheory
open scoped Classical Interval
namespace EAC.ResultI.StrictCone.Newton16
def logMean (F:ℝ→ℝ)(T:ℝ):ℝ:=T⁻¹*(∫s in 0..T,F s)
/-- Multiplicative-scale averaging keeps every dilation in a single weak
cluster. It needs only local mass bounds, not an unproved uniqueness of
the ε→0 pullback current. -/
theorem logMean_shift (F:ℝ→ℝ)(integr:∀a b,IntervalIntegrable F volume a b)(s:ℝ)(M:ℝ)
    (bound:∀u,min 0 s≤u→|F u|≤M)(T:ℝ)(Tpos:0<T):
    |logMean (fun t=>F (t+s)) T-logMean F T|≤T⁻¹*(2*M * |s|):=by
  have eq:(∫u in 0..T,F (u+s))-(∫u in 0..T,F u)=(∫u in T..(T+s),F u)-(∫u in 0..s,F u):=by
    rw [intervalIntegral.integral_comp_add_right,zero_add]
    linarith [intervalIntegral.integral_add_adjacent_intervals (integr 0 s) (integr s (T+s)),intervalIntegral.integral_add_adjacent_intervals (integr 0 T) (integr T (T+s))]
  have part (a:ℝ)(ap:0≤a):|(∫u in a..a+s,F u)|≤M * |s|:=by
    have est:=intervalIntegral.norm_integral_le_of_norm_le_const (f:=F) (a:=a) (b:=a+s) (C:=M) (fun u hu=>by
      apply bound
      have lo:=hu.1.le
      change min a (a+s)≤u at lo
      apply le_trans _ lo
      apply le_min
      · exact le_trans (min_le_left ..) ap
      · linarith [min_le_right (0:ℝ) s])
    simpa [Real.norm_eq_abs] using est
  rw [logMean,logMean,←mul_sub,abs_mul,abs_of_nonneg (inv_nonneg.mpr Tpos.le),eq]
  exact mul_le_mul_of_nonneg_left (by linarith [abs_sub (∫u in T..(T+s),F u) (∫u in 0..s,F u),part T Tpos.le,show |(∫u in 0..s,F u)|≤M * |s| by simpa using part 0 le_rfl]) (inv_nonneg.mpr Tpos.le)
theorem logMean_shift_tendsto (F:ℝ→ℝ)(integr:∀a b,IntervalIntegrable F volume a b)(s:ℝ)(M:ℝ)
    (bound:∀u,min 0 s≤u→|F u|≤M):
    Tendsto (fun T:ℝ=>logMean (fun t=>F (t+s)) T-logMean F T) atTop (𝓝 0):=by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) ((eventually_gt_atTop (0:ℝ)).mono (fun t ht=>logMean_shift F integr s M bound t ht))
  simpa using (tendsto_inv_atTop_zero : Tendsto (fun t:ℝ=>t⁻¹) atTop (𝓝 0)).mul_const (2*M * |s|)
end EAC.ResultI.StrictCone.Newton16
end
