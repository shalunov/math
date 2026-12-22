module
public import OrdinaryOrbitContinuity16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module MeasureTheory CompactlySupportedContinuousMap
open scoped Classical CompactlySupported ENNReal
namespace EAC.ResultI.StrictCone.Newton16
open Weighted15
variable {n:ℕ}
def scaleCC (g:C_c(Vec n,ℝ))(a:ℝ)(ap:0<a):C_c(Vec n,ℝ):=
  let T:Vec n≃ₜVec n:=Homeomorph.smulOfNeZero (a:ℂ) (by exact_mod_cast ap.ne')
  ⟨⟨g∘T,g.continuous.comp T.continuous⟩,g.hasCompactSupport.comp_homeomorph T⟩
@[simp] theorem scaleCC_apply (g:C_c(Vec n,ℝ))(a:ℝ)(ap:0<a)(x:Vec n):
    scaleCC g a ap x=g ((a:ℂ) • x):=rfl
/-- Weak log-Cesàro limit for the real-width family of positive measures,
using only actual dilation covariance and compact-local uniform bounds.
The selected Radon measure has the full real-dilation degree, not just
invariance along an integer subsequence. -/
theorem homogeneous_measure (U:Ultrafilter ℕ)(late:(U:Filter ℕ)≤atTop)
    (μ:ℝ→Measure (Vec n))(q:ℕ)
    (bounds:∀K:Set (Vec n),IsCompact K→∃B:ℝ≥0∞,B≠⊤ ∧ ∀ε,0<ε→μ ε K≤B)
    (cov:∀a,0<a→∀ε,0<ε→∀g:C_c(Vec n,ℝ),(∫x,g x ∂μ (a*ε))= a^q*(∫x,g ((a:ℂ) • x) ∂μ ε)):
    ∃ν:Measure (Vec n),ν.Regular ∧ IsFiniteMeasureOnCompacts ν ∧
    (∀g:C_c(Vec n,ℝ), Tendsto (fun k:ℕ=>logMean (fun t=>∫x,g x ∂μ (Real.exp (-t))) (k+1)) U (𝓝 (∫x,g x ∂ν))) ∧
    ∀g:C_c(Vec n,ℝ),∀a:ℝ,0<a→(∫x,g x ∂ν)=a^q*(∫x,g ((a:ℂ) • x) ∂ν):=by
  have fin (ε:ℝ)(ep:0<ε):IsFiniteMeasureOnCompacts (μ ε):=⟨fun {K} kc=>by
    obtain ⟨B,bn,b⟩:=bounds K kc;exact (b ε ep).trans_lt bn.lt_top⟩
  letI:IsFiniteMeasureOnCompacts (μ 1):=fin 1 one_pos
  letI inst (t:ℝ):IsFiniteMeasureOnCompacts (μ (Real.exp (-t))):=fin _ (Real.exp_pos _)
  let p:=fun t:ℝ=>integralPositiveLinearMap (μ (Real.exp (-t)))
  have ct (g):Continuous (fun t=>p t g):=log_time_cont μ q (fun a ap g=>by simpa using cov a ap 1 one_pos g) g
  have cap (g:C_c(Vec n,ℝ)):∃M:ℝ,∀t,|p t g|≤M:=by
    let K:=tsupport (g:Vec n→ℝ)
    obtain ⟨B,bn,b⟩:=bounds K g.hasCompactSupport
    obtain ⟨M,mn,bd⟩:=test_uniform g
    refine ⟨M*B.toReal,fun t=>?_⟩
    change |∫x,g x ∂μ (Real.exp (-t))|≤_
    rw [←Real.norm_eq_abs]
    have eq:(∫x in K,g x ∂μ (Real.exp (-t)))=∫x,g x ∂μ (Real.exp (-t)):=setIntegral_eq_integral_of_forall_compl_eq_zero fun _ h=>image_eq_zero_of_notMem_tsupport h
    rw [←eq];apply (norm_setIntegral_le_of_norm_le_const g.hasCompactSupport.measure_lt_top (fun x _=>bd x)).trans
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono bn (b _ (Real.exp_pos _))) mn
  obtain ⟨ν,rg,fv,lim⟩:=log_vague_measure U late p ct cap
  have at0 (g:C_c(Vec n,ℝ)):Tendsto (fun k:ℕ=>logMean (fun t=>p t g) (k+1)) U (𝓝 (∫x,g x ∂ν)):=by simpa only [add_zero] using lim g 0
  refine ⟨ν,rg,fv,at0,fun g a ap=>?_⟩
  have ar (t:ℝ):p (t + -Real.log a) g=a^q*p t (scaleCC g a ap):=by
    have ee:Real.exp (-(t + -Real.log a))=a*Real.exp (-t):=by rw [show -(t + -Real.log a)=Real.log a + (-t) by ring,Real.exp_add,Real.exp_log ap]
    change (∫x,g x ∂μ _)=_;rw [ee];exact cov a ap _ (Real.exp_pos _) g
  have h: Tendsto (fun k:ℕ=>logMean (fun t=>p (t + -Real.log a) g) (k+1)) U (𝓝 (a^q*(∫x,g ((a:ℂ) • x) ∂ν))):=by
    apply ((at0 (scaleCC g a ap)).const_mul (a^q)).congr;intro k
    simp only [logMean,ar,intervalIntegral.integral_const_mul];ring
  exact tendsto_nhds_unique (lim g (-Real.log a)) h
end EAC.ResultI.StrictCone.Newton16
end
