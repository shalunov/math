module
public import OrdinaryFourMeasures16
public import StrictEntryMeans16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory CompactlySupportedContinuousMap
open scoped Classical ENNReal ContDiff ComplexConjugate CompactlySupported Interval
namespace EAC.ResultI.StrictCone.Newton16
open Weighted15 Fan EAC.Tropical Ordinary16 Toric16.General16 Normal14
variable {p n d:ℕ} {W:Set (Point n)} {L:Layout W d}
theorem measureRow_finite {S:Set (Vec p)}{π:Vec p→L[ℂ]Vec 3}(pr:ClosedPrime S)(up:¬AtLeast S id 4)
    (C:Catalogue L)(A:Rows 2 n)(R:Branch p n)(B:TraceBank S π){ε:ℝ}(ep:0<ε)(r:Vec p→L[ℂ]ℂ):
    IsFiniteMeasureOnCompacts (measureRow C A R B ε r):=by
  constructor;intro K kc;unfold measureRow Catalogue.component
  rw [Measure.coe_finsetSum,Finset.sum_apply];apply (ENNReal.sum_ne_top.mpr _).lt_top;intro i _
  obtain ⟨c,cf,bd⟩:=C.actual_local_mass i (commonQ C A i) pr up B (phase R) (cellFrame A C R r i) (frame_normal R A C i r) K kc
  exact ((bd ε ep).trans_lt cf.lt_top).ne
theorem row_time_real {S:Set (Vec p)}{π:Vec p→L[ℂ]Vec 3}(pr:ClosedPrime S)(up:¬AtLeast S id 4)
    (cone:∀a:ℂ,a≠0→∀x∈S,a • x∈S)(C:Catalogue L)(A:Rows 2 n)(R:Branch p n)(B:TraceBank S π)(r:Vec p→L[ℂ]ℂ)(f:C_c(Vec p,ℝ)):
    Continuous (fun t:ℝ=>∫x,f x ∂measureRow C A R B (Real.exp (-t)) r):=by
  let μ:=fun ε=>measureRow C A R B ε r
  letI:IsFiniteMeasureOnCompacts (μ 1):=measureRow_finite pr up C A R B one_pos r
  apply log_time_cont μ 4 _ f;intro a ap g
  have eq:=C.test_dilate B (commonQ C A) (phase R) (cellFrame A C R r) 1 a ap cone g g.continuous
  have d:a^(2*3)/a^2=a^4:=by field_simp
  simpa only [μ,measureRow,mul_one,d,smul_eq_mul] using eq
theorem complex_log_observe (U:Ultrafilter ℕ)(μ:ℝ→Measure (Vec p))(ν:Measure (Vec p))
    (fin:∀t,IsFiniteMeasureOnCompacts (μ t))(fv:IsFiniteMeasureOnCompacts ν)
    (ct:∀g:C_c(Vec p,ℝ),Continuous (fun t=>∫x,g x ∂μ t))
    (lim:∀g:C_c(Vec p,ℝ),Tendsto (fun k:ℕ=>logMean (fun t=>∫x,g x ∂μ t) ((k:ℝ)+1)) U (𝓝 (∫x,g x ∂ν)))
    (g:Vec p→ℂ)(gc:Continuous g)(gk:HasCompactSupport g):
    Continuous (fun t=>∫x,g x ∂μ t) ∧ Tendsto (fun k:ℕ=>complexMean (fun t=>∫x,g x ∂μ t) ((k:ℝ)+1)) U (𝓝 (∫x,g x ∂ν)):=by
  let a:C_c(Vec p,ℝ):=⟨⟨_,Complex.continuous_re.comp gc⟩,gk.comp_left Complex.zero_re⟩
  let b:C_c(Vec p,ℝ):=⟨⟨_,Complex.continuous_im.comp gc⟩,gk.comp_left Complex.zero_im⟩
  let F:=fun (ν:Measure (Vec p))(h:C_c(Vec p,ℝ))=>∫x,h x ∂ν
  have spl (γ:Measure (Vec p))(hf:IsFiniteMeasureOnCompacts γ):
      (∫x,g x ∂γ)=(F γ a:ℂ)+Complex.I*(F γ b:ℂ):=by
    have ig:=gc.integrable_of_hasCompactSupport (μ:=γ) gk
    rw [show F γ a=(∫x,g x ∂γ).re from integral_re ig,show F γ b=(∫x,g x ∂γ).im from integral_im ig,mul_comm,Complex.re_add_im]
  have eq:(fun t=>∫x,g x ∂μ t)=fun t=>(F (μ t) a:ℂ)+Complex.I*(F (μ t) b:ℂ):=funext (fun t=>spl _ (fin t))
  rw [eq,spl ν fv];refine ⟨(Complex.continuous_ofReal.comp (ct a)).add ((Complex.continuous_ofReal.comp (ct b)).const_mul _),?_⟩
  have cn (h:C_c(Vec p,ℝ)):Continuous (fun t=>(F (μ t) h:ℂ)):=Complex.continuous_ofReal.comp (ct h)
  apply ((Complex.continuous_ofReal.continuousAt.tendsto.comp (lim a)).add ((Complex.continuous_ofReal.continuousAt.tendsto.comp (lim b)).const_mul Complex.I)).congr
  intro k;dsimp only [Function.comp_apply];unfold complexMean logMean
  rw [intervalIntegral.integral_add ((cn a).intervalIntegrable ..) (((cn b).const_mul _).intervalIntegrable ..), intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal,intervalIntegral.integral_ofReal,Complex.real_smul]
  push_cast;dsimp only [F];ring
theorem actual_row_log {S:Set (Vec p)}{π:Vec p→L[ℂ]Vec 3}(pr:ClosedPrime S)(up:¬AtLeast S id 4)
    (cone:∀a:ℂ,a≠0→∀x∈S,a • x∈S)(C:Catalogue L)(A:Rows 2 n)(R:Branch p n)(B:TraceBank S π)(r:Vec p→L[ℂ]ℂ)(U:Ultrafilter ℕ)(late:(U:Filter ℕ)≤atTop):
    ∃ν:Measure (Vec p),ν.Regular ∧ IsFiniteMeasureOnCompacts ν ∧
    (∀f:Vec p→ℂ,Continuous f→HasCompactSupport f→Continuous (fun t:ℝ=>∫x,f x ∂measureRow C A R B (Real.exp (-t)) r) ∧
       Tendsto (fun k:ℕ=>complexMean (fun t=>∫x,f x ∂measureRow C A R B (Real.exp (-t)) r) ((k:ℝ)+1)) U (𝓝 (∫x,f x ∂ν))) ∧
    ∀g:C_c(Vec p,ℝ),∀a:ℝ,0<a→(∫x,g x ∂ν)=a^4*(∫x,g ((a:ℂ) • x) ∂ν):=by
  obtain ⟨ν,reg,fi,lim,scale⟩:=C.physical_limit pr up cone B (commonQ C A) (phase R) (cellFrame A C R r) (fun i=>frame_normal R A C i r) U late
  exact ⟨ν,reg,fi,fun f fc fk=>complex_log_observe U _ ν (fun t=>measureRow_finite pr up C A R B (Real.exp_pos _) r) fi (row_time_real pr up cone C A R B r) lim f fc fk,scale⟩
end EAC.ResultI.StrictCone.Newton16
end
