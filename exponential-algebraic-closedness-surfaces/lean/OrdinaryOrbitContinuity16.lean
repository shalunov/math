module
public import OrdinaryLogMeasure16
public import OrdinaryLocalMass16
public import StrictDisplacedDilation16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module MeasureTheory CompactlySupportedContinuousMap
open scoped Classical CompactlySupported
namespace EAC.ResultI.StrictCone.Newton16
open Weighted15
variable {n:ℕ}
theorem test_uniform (g:C_c(Vec n,ℝ)):∃T:ℝ,0≤T ∧ ∀x,‖g x‖≤T:=by
  obtain ⟨b,h⟩:=g.hasCompactSupport.exists_bound_of_continuousOn g.continuous.continuousOn
  refine ⟨max 0 b,le_max_left ..,fun x=>?_⟩
  by_cases z:x∈tsupport (g:Vec n→ℝ)
  · exact (h x z).trans (le_max_right ..)
  · simp [image_eq_zero_of_notMem_tsupport z]
theorem scaled_integral_cont (μ:Measure (Vec n))[IsFiniteMeasureOnCompacts μ](g:C_c(Vec n,ℝ))
    {a:ℝ}(ap:0<a): ContinuousAt (fun b:ℝ=>∫x,g ((b:ℂ) • x) ∂μ) a:=by
  let K:=tsupport (g:Vec n→ℝ)
  obtain ⟨R,bd⟩:=g.hasCompactSupport.exists_bound_of_continuousOn (f:=id) continuous_id.continuousOn
  obtain ⟨M,mn,m⟩:=test_uniform g
  let J:Set (Vec n):=closedBall 0 ((max 0 R)/(a/2))
  let B:=J.indicator (fun _:Vec n=>M)
  have inte:Integrable B μ:=(integrable_indicator_iff measurableSet_closedBall).mpr (integrableOn_const (isCompact_closedBall ..).measure_lt_top.ne)
  apply continuousAt_of_dominated (F:=fun (b:ℝ)(x:Vec n)=>g ((b:ℂ) • x)) (bound:=B) (.of_forall (fun b=>(g.continuous.comp (continuous_id.const_smul (b:ℂ))).aestronglyMeasurable)) _ inte
  · exact ae_of_all _ fun x=>g.continuous.continuousAt.comp ((Complex.continuous_ofReal.smul continuous_const).continuousAt)
  · filter_upwards [Ioi_mem_nhds (show a/2<a by linarith)] with b big
    apply ae_of_all;intro x;by_cases xj:x∈J
    · rw [show B x=M from indicator_of_mem xj _];exact m _
    · rw [show B x=0 from indicator_of_notMem xj _]
      have notK:(b:ℂ) • x∉K:=by
        intro h;apply xj;change x∈closedBall 0 (max 0 R/(a/2));rw [mem_closedBall_zero_iff];apply (le_div_iff₀ (half_pos ap)).mpr
        have z:=bd _ h;change ‖(b:ℂ) • x‖≤R at z
        rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ((half_pos ap).trans big)] at z
        exact (by nlinarith [norm_nonneg x,mul_le_mul_of_nonneg_right big.le (norm_nonneg x),le_max_right (0:ℝ) R])
      rw [image_eq_zero_of_notMem_tsupport notK,norm_zero]
theorem log_time_cont (μ:ℝ→Measure (Vec n))[IsFiniteMeasureOnCompacts (μ 1)] (q:ℕ)
    (cov:∀(a:ℝ),0<a→∀g:C_c(Vec n,ℝ),(∫x,g x ∂μ a)=a^q*(∫x,g ((a:ℂ) • x) ∂μ 1)) (g:C_c(Vec n,ℝ)):
    Continuous (fun t:ℝ=>∫x,g x ∂μ (Real.exp (-t))):=by
  have eq:(fun t:ℝ=>∫x,g x ∂μ (Real.exp (-t)))=fun t:ℝ=>(Real.exp (-t))^q*(∫x,g (((Real.exp (-t)):ℂ) • x) ∂μ 1):=
    funext fun t=>cov _ (Real.exp_pos _) g
  rw [eq];apply continuous_iff_continuousAt.mpr;intro t
  have ce:Continuous (fun t:ℝ=>Real.exp (-t)):=Real.continuous_exp.comp continuous_neg
  exact (ce.pow q).continuousAt.mul ((scaled_integral_cont (μ 1) g (Real.exp_pos (-t))).comp (f:=fun t:ℝ=>Real.exp (-t)) ce.continuousAt)
end EAC.ResultI.StrictCone.Newton16
end
