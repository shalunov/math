module
public import WeightedDensityTests15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory CompactlySupportedContinuousMap
open scoped Classical CompactlySupported
namespace EAC.ResultI.Weighted15
variable {n:ℕ}
theorem ae_real_of_cc (μ:Measure (Vec n)) {F G:Vec n→ℝ} (fi:LocallyIntegrable F μ) (gi:LocallyIntegrable G μ)
    (test:∀g:C_c(Vec n,ℝ),(∫x,g x*F x ∂μ)=∫x,g x*G x ∂μ):F=ᵐ[μ]G:=by
  have h:=ae_zero_of_cc μ (F-G) (fi.sub gi) (fun g=>by
    have a:Integrable (fun x=>g x*F x) μ:=fi.integrable_smul_left_of_hasCompactSupport g.continuous g.hasCompactSupport
    have b:Integrable (fun x=>g x*G x) μ:=gi.integrable_smul_left_of_hasCompactSupport g.continuous g.hasCompactSupport
    simp only [Pi.sub_apply,mul_sub]
    rw [integral_sub a b,test,sub_self])
  exact h.mono fun x hx=>sub_eq_zero.mp hx

theorem ae_complex_of_cc (μ:Measure (Vec n)) {F G:Vec n→ℂ} (fi:LocallyIntegrable F μ) (gi:LocallyIntegrable G μ)
    (test:∀g:C_c(Vec n,ℝ),(∫x,(g x:ℂ)*F x ∂μ)=∫x,(g x:ℂ)*G x ∂μ):F=ᵐ[μ]G:=by
  have loc (P:Vec n→ℂ) (p:LocallyIntegrable P μ):
      LocallyIntegrable (fun x=>(P x).re) μ ∧ LocallyIntegrable (fun x=>(P x).im) μ:=
    ⟨locallyIntegrable_iff.mpr (fun K ck=>(p.integrableOn_isCompact ck).re),locallyIntegrable_iff.mpr (fun K ck=>(p.integrableOn_isCompact ck).im)⟩
  have int (P:Vec n→ℂ) (p:LocallyIntegrable P μ) (g:C_c(Vec n,ℝ)):
      Integrable (fun x=>(g x:ℂ)*P x) μ:=p.integrable_smul_left_of_hasCompactSupport (Complex.continuous_ofReal.comp g.continuous) (g.hasCompactSupport.comp_left Complex.ofReal_zero)
  have re (g:C_c(Vec n,ℝ)):=congrArg Complex.re (test g)
  have im (g:C_c(Vec n,ℝ)):=congrArg Complex.im (test g)
  have re' (g:C_c(Vec n,ℝ)):(∫x,g x*(F x).re ∂μ)=∫x,g x*(G x).re ∂μ:=by
    have z:=re g
    rw [←show (∫x,((g x:ℂ)*F x).re ∂μ)=(∫x,(g x:ℂ)*F x ∂μ).re from integral_re (int F fi g),←show (∫x,((g x:ℂ)*G x).re ∂μ)=(∫x,(g x:ℂ)*G x ∂μ).re from integral_re (int G gi g)] at z
    simpa [Complex.mul_re] using z
  have im' (g:C_c(Vec n,ℝ)):(∫x,g x*(F x).im ∂μ)=∫x,g x*(G x).im ∂μ:=by
    have z:=im g
    rw [←show (∫x,((g x:ℂ)*F x).im ∂μ)=(∫x,(g x:ℂ)*F x ∂μ).im from integral_im (int F fi g),←show (∫x,((g x:ℂ)*G x).im ∂μ)=(∫x,(g x:ℂ)*G x ∂μ).im from integral_im (int G gi g)] at z
    simpa [Complex.mul_im] using z
  filter_upwards [ae_real_of_cc μ (loc F fi).1 (loc G gi).1 re',ae_real_of_cc μ (loc F fi).2 (loc G gi).2 im'] with x a b
  exact Complex.ext a b
end EAC.ResultI.Weighted15
end
