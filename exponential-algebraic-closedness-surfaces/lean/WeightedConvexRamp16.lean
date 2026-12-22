module
public import WeightedGlobalGreen16
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory Real
open scoped Classical ContDiff Interval
namespace EAC.ResultI.Weighted15.Divisor16.DepthCut
def ramp (x:ℝ):ℝ:=∫t in (0:ℝ)..x,smoothTransition t
theorem ramp_der (x:ℝ):HasDerivAt ramp (smoothTransition x) x:=
  intervalIntegral.integral_hasDerivAt_right (smoothTransition.continuous.intervalIntegrable _ _)
    smoothTransition.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter smoothTransition.continuousAt
theorem deriv_ramp:deriv ramp=smoothTransition:=funext (fun x=>(ramp_der x).deriv)
theorem smooth_ramp:ContDiff ℝ ∞ ramp:=contDiff_infty_iff_deriv.2 ⟨fun x=>(ramp_der x).differentiableAt,deriv_ramp ▸ smoothTransition.contDiff⟩
theorem positive_second (x:ℝ):0≤deriv (deriv ramp) x:=deriv_ramp ▸ smoothTransition.monotone.deriv_nonneg
theorem ramp_sub (a b:ℝ):ramp b-ramp a=∫t in a..b,smoothTransition t:=by
  have j:=intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (smoothTransition.continuous.intervalIntegrable 0 a) (smoothTransition.continuous.intervalIntegrable a b)
  unfold ramp;linarith
theorem ramp_lip (a b:ℝ):|ramp b-ramp a|≤|b-a|:=by
  rw [ramp_sub];simpa only [Real.norm_eq_abs,one_mul,abs_sub_comm a b] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (C:=(1:ℝ)) (a:=a) (b:=b) (f:=smoothTransition) (fun x _=>by simpa [Real.norm_eq_abs,abs_of_nonneg (smoothTransition.nonneg x)] using smoothTransition.le_one x))
theorem ramp_low {x:ℝ}(hx:x≤0):ramp x=0:=by
  have eq:Set.EqOn smoothTransition (fun _=>0) (uIcc (0:ℝ) x):=fun t tm=>smoothTransition.zero_of_nonpos ((uIcc_of_ge hx ▸ tm).2)
  rw [ramp,intervalIntegral.integral_congr eq];simp
def gate (x:ℝ):ℝ:=ramp x-ramp (x-1)
theorem gate_bounds (x:ℝ):0≤gate x∧gate x≤1:=by
  constructor
  · rw [gate,ramp_sub];exact intervalIntegral.integral_nonneg (by linarith) (fun _ _=>smoothTransition.nonneg _)
  · exact (le_abs_self _).trans (by simpa [gate] using ramp_lip (x-1) x)
theorem gate_low {x:ℝ}(h:x≤0):gate x=0:=by rw [gate,ramp_low h,ramp_low (by linarith)];ring
theorem gate_high {x:ℝ}(h:2≤x):gate x=1:=by
  rw [gate,ramp_sub]
  have eq:Set.EqOn smoothTransition (fun _=>1) (uIcc (x-1) x):=by
    intro t tm;rw [uIcc_of_le (by linarith :x-1≤x)] at tm;exact smoothTransition.one_of_one_le (by linarith [tm.1])
  rw [intervalIntegral.integral_congr eq];simp
theorem gate_smooth:ContDiff ℝ ∞ gate:=smooth_ramp.sub (smooth_ramp.comp (contDiff_id.sub contDiff_const))
end EAC.ResultI.Weighted15.Divisor16.DepthCut
end
