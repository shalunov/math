module
public import WeightedAnalyticCharge16
public import WeightedZeroedWronskian16
@[expose] public section
noncomputable section
open Filter MeromorphicAt MeasureTheory MeromorphicOn Metric Real Set Topology
open scoped Classical
namespace EACJensen16
variable {c:ℂ} {f:ℂ→ℂ} {r R:ℝ}

open Complex
open scoped NNReal ENNReal
theorem coefficient_readout (rad:ℝ≥0)(hr:0<rad)(an:AnalyticOnNhd ℂ f (closedBall c rad))(i:ℕ):
    (cauchyPowerSeries f c rad).coeff i=iteratedDeriv i f c / i.factorial:=by
  have fc:=an c (mem_closedBall_self rad.coe_nonneg)
  have eq:=(an.differentiableOn.hasFPowerSeriesOnBall hr).hasFPowerSeriesAt.eq_formalMultilinearSeries fc.hasFPowerSeriesAt
  rw [eq,FormalMultilinearSeries.coeff_ofScalars]
theorem small_coeffs (rad:ℝ≥0)(hr:0<rad)(g:ℂ→ℂ)(N:ℕ)
    (af:AnalyticOnNhd ℂ f (closedBall c rad))(ag:AnalyticOnNhd ℂ g (closedBall c rad))
    (order:(N:ℕ∞)≤analyticOrderAt g c)(E:ℝ)(err:∀z∈sphere c rad,‖f z-g z‖≤E)
    (i:ℕ)(lt:i<N):
    ‖(cauchyPowerSeries f c rad).coeff i‖≤E*(rad:ℝ)⁻¹^i:=by
  let h:ℂ→ℂ:=f-g
  have ah:AnalyticOnNhd ℂ h (closedBall c rad):=af.sub ag
  have center:c∈closedBall c (rad:ℝ):=mem_closedBall_self rad.coe_nonneg
  have zero:=((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (ag c center)).mp order) i lt
  have ident:(cauchyPowerSeries f c rad).coeff i=(cauchyPowerSeries h c rad).coeff i:=by
    rw [coefficient_readout rad hr af,coefficient_readout rad hr ah]
    have diff:iteratedDeriv i h c=iteratedDeriv i f c-iteratedDeriv i g c:=by
      rw [show h=f+(-g) from sub_eq_add_neg .., iteratedDeriv_add (af c center).contDiffAt (ag c center).neg.contDiffAt,iteratedDeriv_neg];ring
    rw [diff,zero,sub_zero]
  rw [ident,←FormalMultilinearSeries.norm_apply_eq_norm_coef]
  apply (norm_cauchyPowerSeries_le h c (rad:ℝ) i).trans
  rw [abs_of_nonneg rad.coe_nonneg];apply mul_le_mul_of_nonneg_right _ (by positivity)
  change circleAverage (fun z=>‖h z‖) c (rad:ℝ)≤E
  apply circleAverage_mono_on_of_le_circle
  · exact (ah.continuousOn.mono sphere_subset_closedBall).norm.circleIntegrable rad.coe_nonneg
  · rw [abs_of_nonneg rad.coe_nonneg];exact err
end EACJensen16
end
