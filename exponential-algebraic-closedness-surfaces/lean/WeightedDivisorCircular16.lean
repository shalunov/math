module
public import WeightedDivisorTaper16
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Function Real
namespace EAC.ResultI.Weighted15.Divisor16
/-- Fubini for real absolute mass of a translate family, with Haar area in
the center coordinate. This does not require uniform integrability on
individual circles. -/
theorem translated_integrable {T:Type}[MeasurableSpace T](ν:Measure T)[IsFiniteMeasure ν]
    (v:T→ℂ)(vm:Measurable v)(u:ℂ→ℝ)(um:Measurable u)(ui:Integrable u):
    Integrable (fun (p : T × ℂ) => u (p.2+v p.1)) (ν.prod volume):=by
  apply (integrable_prod_iff (um.comp (measurable_snd.add (vm.comp measurable_fst))).aestronglyMeasurable).mpr
  constructor
  · exact ae_of_all _ (fun t=>(measurePreserving_add_right volume (v t)).integrable_comp_of_integrable ui)
  · have eq(t:T):(∫x:ℂ,‖u (x+v t)‖)=∫x:ℂ,‖u x‖:=integral_add_right_eq_self (fun x=>‖u x‖) _
    change Integrable (fun t:T=>∫x:ℂ,‖u (x+v t)‖) ν
    simp_rw [eq];exact integrable_const _
theorem circular_L1 (r:ℝ)(u:ℂ→ℝ)(um:Measurable u)(ui:Integrable u):
    Integrable (fun c=>circleAverage u c r) ∧
    (∫c:ℂ,‖circleAverage u c r‖) ≤ ∫c:ℂ,‖u c‖:=by
  let ν:Measure ℝ:=volume.restrict (Ioc 0 (2*π))
  letI:IsFiniteMeasure ν:=isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc];exact ENNReal.ofReal_ne_top)
  let v(θ:ℝ):ℂ:=circleMap 0 r θ
  have vm:Measurable v:=by unfold v;fun_prop
  let F(θ:ℝ)(c:ℂ):=u (c+v θ)
  have int:Integrable (uncurry F) (ν.prod volume):=translated_integrable ν v vm u um ui
  let d:=(2*π)⁻¹
  have dn:0≤d:=by dsimp [d];positivity
  have avg(c:ℂ):circleAverage u c r=d*(∫θ,F θ c ∂ν):=by
    rw [circleAverage_def,intervalIntegral.integral_of_le Real.two_pi_pos.le]
    change _*_=d*_;congr 1;apply integral_congr_ae;filter_upwards with θ;dsimp [F,v,circleMap];simp
  have base:Integrable (fun c=>∫θ,F θ c ∂ν):=int.integral_prod_right
  have ip:Integrable (fun c=>∫θ,‖F θ c‖ ∂ν):=int.norm.integral_prod_right
  refine ⟨by simp_rw [avg];exact base.const_mul _,?_⟩
  simp_rw [avg,Real.norm_eq_abs,abs_mul,abs_of_nonneg dn]
  rw [integral_const_mul];calc
    _≤d*(∫c:ℂ,∫θ,‖F θ c‖ ∂ν):=mul_le_mul_of_nonneg_left (integral_mono base.abs ip (fun c=>by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=ν) (fun θ=>F θ c))) dn
    _=d*(∫θ,∫c:ℂ,‖F θ c‖ ∂volume ∂ν):=congrArg (d*·) (integral_integral_swap int.norm).symm
    _=∫c:ℂ,|u c|:=by
      have eq(θ:ℝ):(∫c:ℂ,‖F θ c‖)=∫c:ℂ,|u c|:=integral_add_right_eq_self (fun c=>|u c|) (v θ)
      simp_rw [eq];rw [integral_const]
      have mass:ν.real univ=2*π:=by simp only [ν,Measure.real,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal Real.two_pi_pos.le]
      rw [mass,smul_eq_mul,←mul_assoc,inv_mul_cancel₀ Real.two_pi_pos.ne',one_mul]
end EAC.ResultI.Weighted15.Divisor16
end
