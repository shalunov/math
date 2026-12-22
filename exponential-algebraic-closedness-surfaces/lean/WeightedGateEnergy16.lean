module
public import WeightedOldRampMass16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory Complex
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16.DepthCut
def formEnergy (u:Plane→ℝ)(q v:Plane):ℝ:=(fderiv ℝ u q v)^2+(fderiv ℝ u q (I • v))^2
theorem levi_product {u w:Plane→ℝ}{q:Plane}(hu:ContDiffAt ℝ 2 u q)(hw:ContDiffAt ℝ 2 w q)(v:Plane):
    curveLevi (fun x=>u x*w x) q v = u q*curveLevi w q v+w q*curveLevi u q v+
      2*(fderiv ℝ u q v*fderiv ℝ w q v+fderiv ℝ u q (I • v)*fderiv ℝ w q (I • v)):=by
  have de:fderiv ℝ (fun x=>u x*w x) =ᶠ[𝓝 q] fun p=>u p • fderiv ℝ w p + w p • fderiv ℝ u p:=by
    filter_upwards [hu.eventually (by decide),hw.eventually (by decide)] with p a b;exact fderiv_fun_mul (a.differentiableAt (by decide)) (b.differentiableAt (by decide))
  have du:DifferentiableAt ℝ u q:=hu.differentiableAt (by decide)
  have dw:DifferentiableAt ℝ w q:=hw.differentiableAt (by decide)
  have dU:=(hu.fderiv_right (m:=1) (by decide)).differentiableAt one_ne_zero
  have dW:=(hw.fderiv_right (m:=1) (by decide)).differentiableAt one_ne_zero
  unfold curveLevi;rw [de.fderiv_eq,fderiv_fun_add (f:=fun p=>u p • fderiv ℝ w p) (g:=fun p=>w p • fderiv ℝ u p) (du.smul dW) (dw.smul dU),fderiv_fun_smul du dW,fderiv_fun_smul dw dU]
  simp [ContinuousLinearMap.smulRight_apply];ring
theorem levi_square {u:Plane→ℝ}{q:Plane}(u2:ContDiffAt ℝ 2 u q)(v:Plane):
    curveLevi (fun p=>u p^2) q v=2*u q*curveLevi u q v+2*formEnergy u q v:=by
  simp only [pow_two,formEnergy,levi_product u2 u2];ring
theorem nonneg_logRamp (c d:ℝ)(x:ℂ):0≤logRamp c d x:=by
  unfold logRamp;split
  · exact le_rfl
  · by_cases s:0≤c*Real.log ‖x‖+d
    · unfold ramp;exact intervalIntegral.integral_nonneg s (fun _ _=>Real.smoothTransition.nonneg _)
    · rw [ramp_low (le_of_not_ge s)]
theorem energy_square_le {g:Plane→ℂ}{q:Plane}(ag:AnalyticAt ℂ g q){c:ℝ}(hc:0<c)(d:ℝ)(v:Plane):
    2*formEnergy (logRamp c d∘g) q v≤curveLevi (fun x=>logRamp c d (g x)^2) q v:=by
  have u:ContDiffAt ℝ 2 (logRamp c d∘g) q:=((smooth_logRamp hc d).of_le (by decide)).contDiffAt.comp q ((ag.contDiffAt (n:=2)).restrict_scalars ℝ)
  have eq:=levi_square u v
  change _≤curveLevi (fun x=>(logRamp c d∘g) x^2) q v;rw [eq]
  exact le_add_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) (nonneg_logRamp ..)) (positive_spatial_ramp ag hc d v))
theorem levi_sub {u w:Plane→ℝ}{q:Plane}(hu:ContDiffAt ℝ 2 u q)(hw:ContDiffAt ℝ 2 w q)(v:Plane):
    curveLevi (fun x=>u x-w x) q v=curveLevi u q v-curveLevi w q v:=by
  have de:fderiv ℝ (fun x=>u x-w x) =ᶠ[𝓝 q] fun p=>fderiv ℝ u p - fderiv ℝ w p:=by
    filter_upwards [hu.eventually (by decide),hw.eventually (by decide)] with p a b;exact fderiv_fun_sub (a.differentiableAt (by decide)) (b.differentiableAt (by decide))
  unfold curveLevi;rw [de.fderiv_eq,fderiv_fun_sub ((hu.fderiv_right (m:=1) (by decide)).differentiableAt one_ne_zero) ((hw.fderiv_right (m:=1) (by decide)).differentiableAt one_ne_zero)]
  simp;ring
theorem gate_costs {g:Plane→ℂ}{q:Plane}(ag:AnalyticAt ℂ g q){c:ℝ}(hc:0<c)(d:ℝ)(v:Plane):
    let a:=logRamp c d ∘g;let b:=logRamp c (d-1)∘g
    |curveLevi (fun x=>a x-b x) q v|≤curveLevi a q v+curveLevi b q v ∧
    formEnergy (fun x=>a x-b x) q v≤curveLevi (fun x=>a x^2) q v+curveLevi (fun x=>b x^2) q v:=by
  intro a b
  have sm(k:ℝ):ContDiffAt ℝ 2 (logRamp c k∘g) q:=((smooth_logRamp hc k).of_le (by decide)).contDiffAt.comp q ((ag.contDiffAt (n:=2)).restrict_scalars ℝ)
  constructor
  · rw [levi_sub (sm _) (sm _),abs_le];constructor <;> linarith [positive_spatial_ramp ag hc d v,positive_spatial_ramp ag hc (d-1) v]
  · have ca:=energy_square_le ag hc d v;have cb:=energy_square_le ag hc (d-1) v
    refine le_trans ?_ (add_le_add ca cb)
    unfold formEnergy;rw [fderiv_fun_sub ((sm _).differentiableAt (by decide)) ((sm _).differentiableAt (by decide))]
    simp only [ContinuousLinearMap.sub_apply]
    nlinarith [sq_nonneg (fderiv ℝ a q v+fderiv ℝ b q v),sq_nonneg (fderiv ℝ a q (I • v)+fderiv ℝ b q (I • v))]
end EAC.ResultI.Weighted15.Divisor16.DepthCut
end
