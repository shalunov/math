module
public import SKColdPicardElastic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped ENNReal Classical
namespace SKCold.Deficit

abbrev half : Measure ℝ := volume.restrict (Ioi (0:ℝ))
def lorentz (w s : ℝ) : ℝ := 2*w/(s^2+w^2)
def axis (μ : Measure ℝ) (z : ℝ) : ℝ := ∫ w,2*w/(w^2+z) ∂μ
def firstSum (μ : Measure ℝ) : ℝ := 2*(∫ w,w ∂μ)

private theorem lorentz_nonneg {w : ℝ} (hw : 0≤w) (s : ℝ) : 0≤lorentz w s := by
  unfold lorentz
  positivity

theorem lorentz_slice {w : ℝ} (hw : 0<w) :
    Integrable (lorentz w) half ∧ (∫ s,lorentz w s ∂half)=Real.pi := by
  let f := fun y : ℝ => (1+y^2)⁻¹
  have hw' : 0<w⁻¹ := inv_pos.mpr hw
  have hEq (s : ℝ) : lorentz w s=(2/w)*f (w⁻¹*s) := by
    unfold lorentz f
    have hD : 0<s^2+w^2 := (sq_pos_of_pos hw).trans_le (by nlinarith [sq_nonneg s])
    have hn : 0<1+(w⁻¹*s)^2 := by positivity
    field_simp [hw.ne',hD.ne',hn.ne']
    ring
  have hi : IntegrableOn (fun y=>f (w⁻¹*y)) (Ioi (0:ℝ)) volume := by
    apply (integrableOn_Ioi_comp_mul_left_iff f 0 hw').mpr
    simpa only [mul_zero] using (integrable_inv_one_add_sq : Integrable (fun x : ℝ => (1+x^2)⁻¹)).integrableOn
  refine ⟨(hi.const_mul (2/w)).congr (Eventually.of_forall fun s=>(hEq s).symm),?_⟩
  simp_rw [hEq]
  change (∫ s in Ioi (0:ℝ),(2/w)*f (w⁻¹*s))=Real.pi
  rw [integral_const_mul,integral_comp_mul_left_Ioi f 0 hw',mul_zero,inv_inv,smul_eq_mul]
  change (2/w)*(w*(∫ s in Ioi (0:ℝ),(1+s^2)⁻¹))=Real.pi
  rw [integral_Ioi_inv_one_add_sq,Real.arctan_zero,sub_zero]
  field_simp

/-- Exact nonnegative spectral row on the ordinary positive frequency
half-axis. Both allowed deficits below use this same Lorentz/Fubini
calculation; the scale and the factor of π are exact. -/
theorem spectral_weighted_lorentz {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hw : ∀ᵐ w ∂μ,0<w) {F : ℝ→ℝ} (hFm : Measurable F)
    (hFi : Integrable F μ) (hFn : ∀ᵐ w ∂μ,0≤F w) :
    Integrable (fun s=>∫ w,F w*lorentz w s ∂μ) half ∧
    (∫ s,(∫ w,F w*lorentz w s ∂μ) ∂half)=Real.pi*(∫ w,F w ∂μ) := by
  let G := fun p : ℝ×ℝ=>F p.1*lorentz p.1 p.2
  have hm : Measurable G := by
    unfold G lorentz
    exact (hFm.comp measurable_fst).mul
      ((measurable_const.mul measurable_fst).div ((measurable_snd.pow_const _).add (measurable_fst.pow_const _)))
  have hrow : ∀ᵐ w ∂μ, Integrable (fun s=>G (w,s)) half := by
    filter_upwards [hw] with w hp
    exact (lorentz_slice hp).1.const_mul (F w)
  have hn : ∀ᵐ w ∂μ,(∫ s,‖G (w,s)‖ ∂half)=Real.pi*F w := by
    filter_upwards [hw,hFn] with w hp hnp
    have he (s : ℝ) : ‖G (w,s)‖=F w*lorentz w s := by
      change ‖F w*lorentz w s‖=_
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hnp (lorentz_nonneg hp.le s))]
    simp_rw [he]
    rw [integral_const_mul,(lorentz_slice hp).2,mul_comm]
  have hn' : (fun w=>Real.pi*F w)=ᵐ[μ] fun w=>∫ s,‖G (w,s)‖ ∂half := hn.mono fun _ hh=>hh.symm
  have hI : Integrable G (μ.prod half) :=
    (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨hrow,(hFi.const_mul Real.pi).congr hn'⟩
  have hy : ∀ᵐ w ∂μ,(∫ s,G (w,s) ∂half)=Real.pi*F w := by
    filter_upwards [hw] with w hp
    change (∫ s,F w*lorentz w s ∂half)=_
    rw [integral_const_mul,(lorentz_slice hp).2,mul_comm]
  refine ⟨hI.integral_prod_right,?_⟩
  calc
    _ = ∫ w,(∫ s,G (w,s) ∂half) ∂μ :=
      (integral_integral_swap (f:=fun w s=>G (w,s)) hI).symm
    _ = ∫ w,Real.pi*F w ∂μ := integral_congr_ae hy
    _ = _ := integral_const_mul _ _

theorem axis_half_mass (μ : Measure ℝ) [IsProbabilityMeasure μ] (hw : ∀ᵐ w ∂μ,0<w) :
    Integrable (fun s=>axis μ (s^2)) half ∧ (∫ s,axis μ (s^2) ∂half)=Real.pi := by
  have h := spectral_weighted_lorentz hw (measurable_const (a:=(1:ℝ))) (integrable_const (1:ℝ))
    (Eventually.of_forall fun _=>zero_le_one)
  simpa only [one_mul,axis,lorentz,add_comm,integral_const,probReal_univ,smul_eq_mul,mul_one] using h

theorem axis_half_second_subtraction (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hw : ∀ᵐ w ∂μ,0<w) (h₂ : Integrable (fun w : ℝ=>w^2) μ) :
    Integrable (fun s=>firstSum μ-s^2*axis μ (s^2)) half ∧
    (∫ s,(firstSum μ-s^2*axis μ (s^2)) ∂half)=Real.pi*(∫ w,w^2 ∂μ) := by
  have h₁ : Integrable (fun w : ℝ=>w) μ := ((integrable_const (1:ℝ)).add h₂).mono'
    measurable_id.aestronglyMeasurable (hw.mono fun w h=>by
      rw [Real.norm_eq_abs,abs_of_pos h]
      change w≤1+w^2
      nlinarith [sq_nonneg (w-1)])
  have h := spectral_weighted_lorentz hw (measurable_id.pow_const 2) h₂
    (Eventually.of_forall fun w=>sq_nonneg w)
  have he (s : ℝ) (hs : s∈Ioi (0:ℝ)) :
      (∫ w,w^2*lorentz w s ∂μ)=firstSum μ-s^2*axis μ (s^2) := by
    have hL : Integrable (fun w=>lorentz w s) μ := (integrable_const s⁻¹).mono'
      ((measurable_const.mul measurable_id).div
        (measurable_const.add (measurable_id.pow_const 2))).aestronglyMeasurable (hw.mono fun w hp=>by
        have hsp : 0<s := hs
        rw [Real.norm_eq_abs,abs_of_nonneg (lorentz_nonneg hp.le s)]
        rw [←one_div]
        apply (le_div_iff₀ hsp).mpr
        unfold lorentz
        rw [div_mul_eq_mul_div,div_le_iff₀ (add_pos_of_pos_of_nonneg (sq_pos_of_pos hsp) (sq_nonneg _)),one_mul]
        nlinarith [sq_nonneg (w-s)])
    calc
      _ = ∫ w,2*w-s^2*lorentz w s ∂μ := by
        apply integral_congr_ae
        filter_upwards [hw] with w hp
        have hs' : 0<s := hs
        have hD : 0<s^2+w^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hs') (sq_nonneg _)
        unfold lorentz
        field_simp [hD.ne']
        ring
      _ = _ := by
        rw [integral_sub (h₁.const_mul 2) (hL.const_mul _),integral_const_mul,integral_const_mul]
        simp only [firstSum,axis,lorentz,add_comm]
  have hEq : (fun s=>∫ w,w^2*lorentz w s ∂μ)=ᵐ[half] fun s=>firstSum μ-s^2*axis μ (s^2) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with s hs
    exact he s hs
  exact ⟨h.1.congr hEq,(integral_congr_ae hEq).symm.trans h.2⟩

/-- Reusable exact physical Ward value after the already checked full
second moment is supplied, without using the fifth or any Schur law. -/
theorem axis_physical_second_subtraction {Γ : ℝ} {C : ℝ→ℝ} (m : PhysicalPicardSpectrum Γ C)
    (hC : Integrable C)
    (hW : (∫⁻ w,ENNReal.ofReal (w^2) ∂(m.law : Measure ℝ))=ENNReal.ofReal (4*Γ^2)) :
    Integrable (fun s=>firstSum (m.law : Measure ℝ)-s^2*axis m.law (s^2)) half ∧
    (∫ s,(firstSum (m.law : Measure ℝ)-s^2*axis m.law (s^2)) ∂half)=4*Real.pi*Γ^2 := by
  have ha := m.positive_of_integrable hC
  have hm : Integrable (fun w : ℝ=>w^2) (m.law : Measure ℝ) := by
    refine ⟨(measurable_id.pow_const _).aestronglyMeasurable,?_⟩
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun w=>sq_nonneg w)).mpr
      (hW.trans_lt ENNReal.ofReal_lt_top)
  have hh := axis_half_second_subtraction (m.law : Measure ℝ) ha hm
  have he := ofReal_integral_eq_lintegral_ofReal hm (Eventually.of_forall fun w=>sq_nonneg w)
  have hR : (∫ w,w^2 ∂(m.law : Measure ℝ))=4*Γ^2 :=
    (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun w=>sq_nonneg w)
      (mul_nonneg (by norm_num) (sq_nonneg Γ))).mp (he.trans hW)
  refine ⟨hh.1,?_⟩
  rw [hh.2,hR]
  ring

end SKCold.Deficit
end
#print axioms SKCold.Deficit.lorentz_slice
#print axioms SKCold.Deficit.spectral_weighted_lorentz
#print axioms SKCold.Deficit.axis_half_mass
#print axioms SKCold.Deficit.axis_physical_second_subtraction
