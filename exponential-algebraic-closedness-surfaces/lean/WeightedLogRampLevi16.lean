module
public import WeightedConvexRamp16
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory Real Complex InnerProductSpace Laplacian
open scoped Classical ContDiff
namespace EAC.ResultI.Weighted15.Divisor16.DepthCut
theorem dir2_comp {h:ℝ→ℝ}{u:ℂ→ℝ}{z:ℂ}(hc:ContDiff ℝ 2 h)(uc:ContDiffAt ℝ 2 u z)(v:ℂ):
    dir (dir (h∘u) v) v z=deriv (deriv h) (u z)*(dir u v z)^2+deriv h (u z)*dir (dir u v) v z:=by
  have dh:=hc.differentiable (by decide)
  have d2: Differentiable ℝ (deriv h):=(ContDiff.deriv' (n:=1) hc).differentiable one_ne_zero
  have eq:dir (h∘u) v =ᶠ[𝓝 z] (fun t=>deriv h (u t)*dir u v t):=by
    filter_upwards [uc.eventually (by decide)] with t ut
    rw [dir,((dh _).hasDerivAt.comp_hasFDerivAt t (ut.differentiableAt (by decide)).hasFDerivAt).fderiv]
    simp [dir,mul_comm]
  have w:DifferentiableAt ℝ (dir u v) z:=((uc.fderiv_right (m:=1) (by decide)).clm_apply contDiffAt_const).differentiableAt one_ne_zero
  have du:HasFDerivAt (deriv h∘u) _ z:=(d2 _).hasDerivAt.comp_hasFDerivAt z (uc.differentiableAt (by decide)).hasFDerivAt
  rw [dir,eq.fderiv_eq];change fderiv ℝ ((deriv h∘u) * dir u v) z v=_
  rw [(du.mul w.hasFDerivAt).fderiv]
  simp [dir,pow_two];ring
theorem lap_zero {u:ℂ→ℝ}{z:ℂ}(h:HarmonicAt u z):testLap u z=0:=by
  have eq(v:ℂ):dir (dir u v) v z=fderiv ℝ (fderiv ℝ u) z v v:=by
    rw [dir];change (fderiv ℝ (fun x=>fderiv ℝ u x v) z) v=_
    rw [fderiv_clm_apply ((h.1.fderiv_right (m:=1) (by decide)).differentiableAt one_ne_zero) (differentiableAt_const v)]
    simp
  have hz:=h.2.eq_of_nhds
  simpa [testLap,eq,laplacian_eq_iteratedFDeriv_complexPlane,iteratedFDeriv_two_apply] using hz
theorem lap_comp_nonneg {u:ℂ→ℝ}{z:ℂ}(hm:HarmonicAt u z):0≤testLap (ramp∘u) z:=by
  have eq:=lap_zero hm
  rw [testLap,dir2_comp (smooth_ramp.of_le (by decide)) hm.1,dir2_comp (smooth_ramp.of_le (by decide)) hm.1]
  unfold testLap at eq
  nlinarith [mul_nonneg (positive_second (u z)) (sq_nonneg (dir u 1 z)),mul_nonneg (positive_second (u z)) (sq_nonneg (dir u I z)),congrArg (fun a:ℝ=>deriv ramp (u z)*a) eq]
def logRamp (c d:ℝ)(x:ℂ):ℝ:=if x=0 then 0 else ramp (c*Real.log ‖x‖+d)
theorem near_origin {c:ℝ}(hc:0<c)(d:ℝ):logRamp c d =ᶠ[𝓝 0] 0:=by
  filter_upwards [continuous_norm.continuousAt.eventually_lt_const (show ‖(0:ℂ)‖<Real.exp (-d/c) by simpa using Real.exp_pos (-d/c))] with x hx
  by_cases zero:x=0
  · simp [logRamp,zero]
  · have m:=((Real.log_lt_iff_lt_exp (norm_pos_iff.mpr zero)).2 hx)
    have lt:Real.log ‖x‖*c< -d:=(lt_div_iff₀ hc).mp m
    simp [logRamp,zero,ramp_low (show c*Real.log ‖x‖+d≤0 by linarith [mul_comm c (Real.log ‖x‖)])]
theorem smooth_logRamp {c:ℝ}(hc:0<c)(d:ℝ):ContDiff ℝ ∞ (logRamp c d):=by
  apply contDiff_iff_contDiffAt.mpr;intro x;by_cases eq:x=0
  · subst x;exact contDiffAt_const.congr_of_eventuallyEq (near_origin hc d)
  · have sm:ContDiffAt ℝ ∞ (fun y:ℂ=>Real.log ‖y‖) x:=(contDiffAt_id.norm ℝ eq).log (norm_ne_zero_iff.mpr eq)
    apply (smooth_ramp.contDiffAt.comp x (((contDiffAt_const (c:=c)).mul sm).add (contDiffAt_const (c:=d)))).congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds eq] with y hy;simp [logRamp,hy]
theorem lap_logRamp {g:ℂ→ℂ}{z:ℂ}(ag:AnalyticAt ℂ g z){c:ℝ}(hc:0<c)(d:ℝ):
    0≤testLap (logRamp c d∘g) z:=by
  have cong {a b:ℂ→ℝ}(e:a=ᶠ[𝓝 z] b):testLap a z=testLap b z:=by
    have hd(v):dir a v =ᶠ[𝓝 z] dir b v:=e.eventuallyEq_nhds.mono fun x ex=>congrArg (fun l:ℂ→L[ℝ]ℝ=>l v) ex.fderiv_eq
    simp only [testLap,dir,(hd 1).fderiv_eq,(hd I).fderiv_eq]
  by_cases gz:g z=0
  · have e:logRamp c d ∘ g=ᶠ[𝓝 z] fun _=>0:=(near_origin hc d).comp_tendsto (gz ▸ ag.continuousAt)
    rw [cong e,lap_off (by simp)]
  · have e:logRamp c d∘g=ᶠ[𝓝 z] ramp ∘ (fun t=>c*Real.log ‖g t‖+d):=(ag.continuousAt.eventually_ne gz).mono fun x h=>by simp [comp_def,logRamp,h]
    rw [cong e];apply lap_comp_nonneg
    exact (ag.harmonicAt_log_norm gz).const_smul.add (harmonicAt_const d)
end EAC.ResultI.Weighted15.Divisor16.DepthCut
end
