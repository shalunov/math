module
public import StrictEntryMeans16
public import WeightedWallRemoval15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ContDiff
namespace EAC.ResultI.StrictCone.Newton16
open Weighted15 Weighted15.Fan
variable {n:ℕ}
def matrixAction (μ:Measure (Vec n))(M:Fin n→Fin n→Vec n→ℂ)(c:ℂ):TestAction n:=
  fun i j h=>c*∫x,h x*M i j x ∂μ
theorem abs_action_limit (μ:Measure (Vec (n+1)))(J:Vec (n+1)→ℂ)(li:LocallyIntegrable J μ)
    (h:Vec (n+1)→ℂ)(hc:Continuous h)(hs:HasCompactSupport h):
    Tendsto (fun m=>∫x,(h x*absWall (width m) x)*J x ∂μ) atTop (𝓝 (∫x,(h x*timeAbs x)*J x ∂μ)):=by
  let B:=fun x=>h x*J x
  have ib:Integrable B μ:=li.integrable_smul_left_of_hasCompactSupport hc hs
  have err (m:ℕ)(x:Vec (n+1)):‖absWall (width m) x-timeAbs x‖≤2*width m:=by
    change ‖((absApprox _ (timeIm x):ℝ):ℂ)-((|timeIm x|:ℝ):ℂ)‖≤_
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs];exact absApprox_error (width_pos _) _
  have ia m:Integrable (fun x=>h x*absWall (width m) x*J x) μ:=
    li.integrable_smul_left_of_hasCompactSupport (hc.mul (absWall_smooth _).continuous) hs.mul_right
  have ic:Integrable (fun x=>h x*timeAbs x*J x) μ:=li.integrable_smul_left_of_hasCompactSupport (hc.mul timeAbs_cont) hs.mul_right
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g:=fun _:ℕ=>(0:ℝ)) tendsto_const_nhds
    (show Tendsto (fun m=>2*width m*(∫x,‖B x‖ ∂μ)) atTop (𝓝 0) by simpa using (width_lim.const_mul 2).mul_const (∫x,‖B x‖ ∂μ)) (fun _=>norm_nonneg _)
  intro m;dsimp only;rw [←integral_sub (ia m) ic,←integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono ((ia m).sub ic).norm (ib.norm.const_mul _) ?_)
  intro x;change ‖h x*absWall (width m) x*J x-h x*timeAbs x*J x‖≤_
  rw [show h x*absWall _ x*J x-h x*timeAbs x*J x=(absWall _ x-timeAbs x)*B x by dsimp [B];ring,norm_mul]
  exact mul_le_mul_of_nonneg_right (err m x) (norm_nonneg _)
theorem realized_abs_limit (μ:Measure (Vec (n+1)))(M:Fin (n+1)→Fin (n+1)→Vec (n+1)→ℂ)(li:∀i j,LocallyIntegrable (M i j) μ)
    (c:ℂ)(f:Vec (n+1)→ℂ)(fs:Smooth f)(fc:HasCompactSupport f):
    Tendsto (fun m=>matrixHessian (matrixAction μ M c) (absWall (width m)) f) atTop (𝓝 (matrixHessian (matrixAction μ M c) timeAbs f)):=by
  apply tendsto_finsetSum _;intro j _;apply tendsto_finsetSum _;intro i _
  exact (abs_action_limit μ _ (li i j) _ (leviCoeff_smooth i j fs).continuous (leviCoeff_compact i j fc)).const_mul c
/-- Any realization of the COMMON orbit limits, including the factor-four
normalization from the actual graph Gram, has zero diagonal wall curvature.
This imports no special Newton representation or absolute-wall closure. -/
theorem EntryMeans.zero_curvature {U:Ultrafilter ℕ}{V:Set (Vec (n+1))}{π:Vec (n+1)→Vec 3}{F:ℝ→FourField (n+1)}
    (pr:ClosedPrime V)(up:¬AtLeast V id 4)(cl:CycleClosed V π)(bc:∀ε>0,BiClosed (F ε))(late:(U:Filter ℕ)≤atTop)
    (μ:Measure (Vec (n+1)))(M:Fin (n+1)→Fin (n+1)→Vec (n+1)→ℂ)(li:∀i j,LocallyIntegrable (M i j) μ)
    (D:Vec (n+1)→ℝ)(diag:∀ᵐx ∂μ,M 0 0 x=(D x:ℂ)){c:ℂ}(cn:c≠0)
    (R:EntryMeans U V π F (matrixAction μ M c))
    (zero:∀f:Vec (n+1)→ℂ,Smooth f→HasCompactSupport f→Tendsto (fun ε=>fourHessian V π (F ε) timeAbs f) (𝓝[>]0) (𝓝 0)):
    ZeroWallCurvature μ D:=by
  intro ρ rs rc
  let f:=fun x=>(ρ x:ℂ)*(ρ x:ℂ)
  have fs:Smooth f:=rs.mul rs
  have fc:HasCompactSupport f:=(rc.comp_left Complex.ofReal_zero).mul_left
  have l:=realized_abs_limit μ M li c f fs fc
  rw [R.abs_zero late f fs fc (zero f fs fc)] at l
  let E:=fun m=>∫x,thinKernel absKernel (width m) (timeIm x)*((ρ x)^2*D x) ∂μ
  have eq m:matrixHessian (matrixAction μ M c) (absWall (width m)) f=(c/2)*(E m:ℂ):=by
    rw [R.smooth_wall pr up cl bc f fs fc (width_pos _),matrixAction]
    dsimp only [E];rw [←integral_complex_ofReal]
    have ix:(∫x,((thinKernel absKernel (width m) (timeIm x):ℂ)*f x)*M 0 0 x ∂μ)=
        (∫x,((thinKernel absKernel (width m) (timeIm x)*((ρ x)^2*D x):ℝ):ℂ) ∂μ):=by
      apply integral_congr_ae;filter_upwards [diag] with x hx;dsimp only [f];rw [hx];push_cast;ring
    rw [ix];ring
  simp only [eq] at l
  have back:=l.const_mul (c/2)⁻¹
  have nc:c/2≠0:=div_ne_zero cn (by norm_num)
  simp only [←mul_assoc,inv_mul_cancel₀ nc,one_mul,mul_zero] at back
  simpa only [Function.comp_def,Complex.ofReal_re,Complex.zero_re] using Complex.continuous_re.continuousAt.tendsto.comp back
end EAC.ResultI.StrictCone.Newton16
end
