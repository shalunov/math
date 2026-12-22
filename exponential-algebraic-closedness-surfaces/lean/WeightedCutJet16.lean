module
public import WeightedLogCut16
@[expose] public section
noncomputable section
open Filter Topology MeasureTheory MeromorphicOn MeromorphicAt Set Metric Real ComplexConjugate
namespace EAC.ResultI.Weighted15.Divisor16
theorem logNorm_fderiv {f:ℂ→ℂ}{z:ℂ}(az:AnalyticAt ℂ f z)(nz:f z≠0)(v:ℂ):
    fderiv ℝ (fun w=>log ‖f w‖) z v = (logDeriv f z*v).re:=by
  let p:ℂ→ℂ:=fun w=>f w/f z
  have dp:HasDerivAt p (deriv f z/f z) z:=az.differentiableAt.hasDerivAt.div_const _
  have p1:p z=1:=div_self nz
  have dc:HasDerivAt (Complex.log ∘ p) (deriv f z/f z) z:=by
    have v:= (Complex.hasDerivAt_log (show p z∈Complex.slitPlane by rw [p1];simp)).comp z dp
    simpa only [p1,inv_one,one_mul] using v
  have dr:=Complex.reCLM.hasFDerivAt.comp z (dc.hasFDerivAt.restrictScalars ℝ)
  have eq:(fun w=>log ‖f w‖)=ᶠ[𝓝 z] fun w=>(Complex.log (p w)).re + log ‖f z‖:=by
    filter_upwards [az.continuousAt.eventually_ne nz] with w nw
    rw [Complex.log_re];simp [p,log_div (norm_ne_zero_iff.mpr nw) (norm_ne_zero_iff.mpr nz)]
  have d:=dr.add_const (log ‖f z‖)
  rw [eq.fderiv_eq,show fderiv ℝ (fun w=>(Complex.log (p w)).re + log ‖f z‖) z=_ from d.fderiv]
  simp [logDeriv_apply,mul_comm]
def cutFactor (a:ℝ)(f:ℂ→ℂ)(z:ℂ):ℝ:=
  if exp (a-1)<‖f z‖ then deriv hinge (log ‖f z‖-a) else 0
theorem cut_jet (a:ℝ){f:ℂ→ℂ}{z:ℂ}(az:AnalyticAt ℂ f z):
    ContDiffAt ℝ 1 (cutPotential a f) z ∧ ∀v,
    fderiv ℝ (cutPotential a f) z v=cutFactor a f z*(logDeriv f z*v).re:=by
  by_cases hi:exp (a-1)<‖f z‖
  · have nz:f z≠0:=norm_pos_iff.mp ((exp_pos _).trans hi)
    have h:ContDiffAt ℝ 1 (fun w=>log ‖f w‖) z:=((az.contDiffAt.restrict_scalars ℝ).norm ℝ nz).log (norm_ne_zero_iff.mpr nz)
    have e:cutPotential a f =ᶠ[𝓝 z] fun w=>a+hinge (log ‖f w‖-a):=by
      filter_upwards [az.continuousAt.norm.eventually_const_lt hi] with w hw;simp [cutPotential,max_eq_right hw.le]
    refine ⟨(contDiffAt_const.add (hinge_sm.contDiffAt.comp z (h.sub contDiffAt_const))).congr_of_eventuallyEq e,?_⟩
    intro v
    have d:=((hinge_sm (k:=1)).differentiable one_ne_zero (log ‖f z‖-a)).hasDerivAt.comp_hasFDerivAt z ((h.differentiableAt one_ne_zero).hasFDerivAt.sub_const a)
    have dd:=d.const_add a
    rw [e.fderiv_eq,show fderiv ℝ (fun w=>a+hinge (log ‖f w‖-a)) z=_ from dd.fderiv]
    simp [cutFactor,hi,logNorm_fderiv az nz]
  · have small:‖f z‖<exp a:=(le_of_not_gt hi).trans_lt (exp_lt_exp.mpr (by linarith))
    have e:cutPotential a f =ᶠ[𝓝 z] fun _=>a:=by
      filter_upwards [az.continuousAt.norm.eventually_lt_const small] with w hw
      have lb:0<max (exp (a-1)) ‖f w‖:=(exp_pos _).trans_le (le_max_left ..)
      have up:max (exp (a-1)) ‖f w‖≤exp a:=max_le ((exp_le_exp.mpr (by linarith))) hw.le
      have hl:log (max (exp (a-1)) ‖f w‖)≤a:=(log_le_iff_le_exp lb).mpr up
      simp [cutPotential,hinge_low (sub_nonpos.mpr hl)]
    exact ⟨contDiffAt_const.congr_of_eventuallyEq e,fun v=>by rw [e.fderiv_eq];simp [cutFactor,hi]⟩
theorem cutFactor_high {a:ℝ}{f:ℂ→ℂ}{z:ℂ}(h:exp (a+1)<‖f z‖):cutFactor a f z=1:=by
  have hi:exp (a-1)<‖f z‖:=(exp_lt_exp.mpr (by linarith)).trans h
  have hp:0<‖f z‖:=(exp_pos _).trans h
  have ll:a+1<log ‖f z‖:=(lt_log_iff_exp_lt hp).mpr h
  simp [cutFactor,hi,hinge_high_deriv (by linarith : 1<log ‖f z‖-a)]
theorem cutFactor_bounded:∃K:ℝ,1≤K ∧ ∀(a:ℝ)(f:ℂ→ℂ)(z:ℂ),|1-cutFactor a f z|≤K:=by
  obtain ⟨K,k,b⟩:=hinge_slope_bound;refine ⟨K,k,fun a f z=>?_⟩;unfold cutFactor;split
  · apply b
  · simpa using k
end EAC.ResultI.Weighted15.Divisor16
end
