module
public import WeightedAngularPSD15
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace EAC.ResultI.Weighted15

def angularRN (ν μ:Measure ℝ):ℝ→ℝ:=fun x=>(ν.rnDeriv μ x).toReal
theorem angular_rn_integrable (ν μ:Measure ℝ) [IsFiniteMeasure ν]:
    Integrable (angularRN ν μ) μ:=by
  unfold angularRN
  simpa only [integrableOn_univ] using (Measure.integrableOn_toReal_rnDeriv (ν:=μ) (μ:=ν) (s:=univ) (measure_ne_top _ _))

theorem angular_rn_mul (ν μ:Measure ℝ) [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (dom:ν≪μ) (f:ℝ→ℝ):
    (∫x,f x*angularRN ν μ x ∂μ)=∫x,f x ∂ν:=by
  simpa only [mul_comm,angularRN] using (integral_toReal_rnDeriv_mul (f:=f) dom)

theorem angular_rn_null (ν μ:Measure ℝ) [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (dom:ν≪μ) {s:Set ℝ} (hs:MeasurableSet s) (null:ν s=0):
    ∀ᵐ x ∂μ,x∈s → angularRN ν μ x=0:=by
  apply (ae_restrict_iff' hs).mp
  exact (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x=>ENNReal.toReal_nonneg)
    (angular_rn_integrable ν μ).integrableOn).mp (by
      rw [Measure.setIntegral_toReal_rnDeriv dom s,measureReal_def,null];rfl)

theorem angular_rn_zero_measure (ν μ:Measure ℝ) [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (dom:ν≪μ) (hz:angularRN ν μ=ᵐ[μ]0):ν=0:=by
  have h:(∫x,angularRN ν μ x ∂μ)=0:=by rw [integral_congr_ae hz];simp
  rw [show (∫x,angularRN ν μ x ∂μ)=ν.real univ from Measure.integral_toReal_rnDeriv dom,measureReal_def] at h
  exact Measure.measure_univ_eq_zero.mp (((ENNReal.toReal_eq_zero_iff _).mp h).resolve_right (measure_ne_top ν univ))

theorem angular_rn_psd (μ E Cp Cn F:Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure E] [IsFiniteMeasure Cp] [IsFiniteMeasure Cn] [IsFiniteMeasure F]
    (e:E≪μ) (p:Cp≪μ) (n:Cn≪μ) (f:F≪μ)
    (pos:∀(q:ℚ) (s:Set ℝ),MeasurableSet s→0≤(q:ℝ)^2*E.real s+2*q*(Cp.real s-Cn.real s)+F.real s):
    ∀ᵐ x ∂μ,0≤angularRN E μ x ∧ 0≤angularRN F μ x ∧
       (angularRN Cp μ x-angularRN Cn μ x)^2≤angularRN E μ x*angularRN F μ x:=by
  have P:=angular_rn_integrable Cp μ
  have N:=angular_rn_integrable Cn μ
  apply angular_psd_of_sets μ (angular_rn_integrable E μ) (P.sub N) (angular_rn_integrable F μ) (ae_of_all _ fun _=>ENNReal.toReal_nonneg)
  intro q s hs _
  change 0≤ (q:ℝ)^2*(∫x in s,(E.rnDeriv μ x).toReal ∂μ)+2*q*(∫x in s,(angularRN Cp μ x-angularRN Cn μ x) ∂μ)+(∫x in s,(F.rnDeriv μ x).toReal ∂μ)
  rw [integral_sub P.integrableOn N.integrableOn]
  simp only [angularRN,Measure.setIntegral_toReal_rnDeriv e,Measure.setIntegral_toReal_rnDeriv p,
    Measure.setIntegral_toReal_rnDeriv n,Measure.setIntegral_toReal_rnDeriv f]
  exact pos q s hs
end EAC.ResultI.Weighted15
end
