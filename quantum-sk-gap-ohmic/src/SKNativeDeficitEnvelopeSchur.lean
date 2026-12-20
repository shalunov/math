module
public import SKNativeDeficitProperWeight
public import SKNativeDeficitRootBound
public import SKNativeDeficitWardBounds

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal Classical
namespace SKCold.Deficit

/-- The baseline quadratic envelope does not assume κ>0. This avoids
using the later numerical positivity (which itself uses the envelope)
to justify the envelope for the permitted first sum. -/
theorem stieltjes_baseline (ν : Measure ℝ) [IsFiniteMeasure ν]
    (t : ℝ→ℝ) (htm : Measurable t) (ht : ∀ᵐ w ∂ν,0<t w)
    (hi₀ : Integrable (fun w=>1/t w) ν)
    (hStatic : stieltjes ν t 0≤1/2) {M z : ℝ}
    (hM : ν.real univ=M) (hMp : 0<M) (hz : 0<z) :
    2+z/M≤(stieltjes ν t z)⁻¹ := by
  let S := stieltjes ν t z
  let h (w : ℝ) := 1/(z+t w)
  have hν : 0<ν univ := by
    refine (ENNReal.toReal_pos_iff.mp ?_).1
    change 0<ν.real univ
    rwa [hM]
  have hm : Measurable h := measurable_const.div (measurable_const.add htm)
  have hInt : Integrable h ν := by
    refine (integrable_const (1/z)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ht] with w hw
    change |1/(z+t w)|≤1/z
    rw [abs_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le hz (by linarith only [hw])
  have hS : 0<S := by
    apply (integral_pos_iff_support_of_nonneg_ae _ hInt).mpr
    · exact hν.trans_le (measure_mono_ae (ht.mono fun w hw _=>
        (div_pos (by norm_num) (by positivity : 0<z+t w)).ne'))
    · exact ht.mono fun w hw=>one_div_nonneg.mpr (by positivity)
  have hg₀ : Integrable (fun w=>h w^2) ν := by
    refine (integrable_const ((1/z)^2)).mono' (hm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ht] with w hw
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    unfold h
    exact pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le hz (by linarith only [hw])) _
  have hg₁ : Integrable (fun w=>t w*h w^2) ν := by
    refine hInt.mono' (htm.mul (hm.pow_const 2)).aestronglyMeasurable ?_
    filter_upwards [ht] with w hw
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hw.le (sq_nonneg _))]
    have hZ : 0<z+t w := by positivity
    unfold h
    rw [div_pow,one_pow,mul_one_div,pow_two]
    apply (div_le_div_iff₀ (mul_pos hZ hZ) hZ).mpr
    nlinarith only [mul_pos hz hZ]
  have hg₁n : 0≤∫ w,t w*h w^2 ∂ν := integral_nonneg_of_ae
    (ht.mono fun w hw=>mul_nonneg hw.le (sq_nonneg _))
  have hg₀l : S^2≤M*(∫ w,h w^2 ∂ν) := by
    have hh := ordinary_covariance_cauchy hg₀
      (show Integrable (fun _ : ℝ=>(1:ℝ)^2) ν from integrable_const _)
      (show Integrable (fun w=>h w*1) ν by simpa only [mul_one] using hInt)
    simpa only [mul_one,one_mul,one_pow,integral_const,smul_eq_mul,hM,mul_comm,S,stieltjes,h] using hh
  have hg₁l : 2*S^2≤∫ w,t w*h w^2 ∂ν := by
    have hh := weighted_cauchy ht hi₀ hInt hg₁
    have hst : (∫ w,1/t w ∂ν)≤1/2 := by simpa only [stieltjes,zero_add] using hStatic
    have hh' := hh.trans (mul_le_mul_of_nonneg_right hst hg₁n)
    change S^2≤_ at hh'
    linarith only [hh']
  have hE : z*(∫ w,h w^2 ∂ν)+(∫ w,t w*h w^2 ∂ν)=S := by
    rw [←integral_const_mul,←integral_add (hg₀.const_mul z) hg₁]
    apply integral_congr_ae
    filter_upwards [ht] with w hw
    change z*h w^2+t w*h w^2=h w
    unfold h
    field_simp [(show 0<z+t w by positivity).ne']
  have ha := mul_le_mul_of_nonneg_left ((div_le_iff₀ hMp).mpr (by
    simpa only [mul_comm] using hg₀l)) hz.le
  have hh : (2+z/M)*S^2≤S := by
    calc
      _ = 2*S^2+z*(S^2/M) := by ring
      _ ≤ (∫ w,t w*h w^2 ∂ν)+z*(∫ w,h w^2 ∂ν) := add_le_add hg₁l ha
      _ = S := by rw [add_comm,hE]
  change 2+z/M≤S⁻¹
  rw [←one_div]
  apply (le_div_iff₀ hS).mpr
  apply (le_of_mul_le_mul_right _ hS)
  simpa only [mul_assoc,←pow_two,one_mul] using hh

/-- Exact two physical deficit integrals and all Q/T envelope bounds,
provided the already identified source axis lies under the baseline
root. This closes the original mathematical normalization step. -/
theorem source_deficits_of_envelope {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hp : ∀ᵐ w ∂μ,0<w) (h₂ : Integrable (fun w : ℝ=>w^2) μ)
    {M Γ : ℝ} (hM : 0<M) (hFirst : firstSum μ=M)
    (hSecond : (∫ w,w^2 ∂μ)=4*Γ^2)
    (hEnv : ∀ s : ℝ,0<s → axis μ (s^2)≤envelope M s) :
    let W (s : ℝ) := envelope M s-axis μ (s^2)
    Integrable W half ∧ Integrable (fun s=>s^2*W s) half ∧
      (∫ s,W s ∂half)=4*Real.sqrt M/3-Real.pi ∧
      (∫ s,s^2*W s ∂half)=4*Real.pi*Γ^2-32/15*M*Real.sqrt M ∧
      0≤(∫ s,W s ∂half) ∧ 0≤∫ s,s^2*W s ∂half := by
  dsimp only
  have hE₀ := envelope_integral M hM 0
  have hE₂ := envelope_subtraction_integral M hM
  norm_num at hE₀
  have hS₀ := axis_half_mass μ hp
  have hS₂ := axis_half_second_subtraction μ hp h₂
  rw [hFirst] at hS₂
  have he (s : ℝ) : s^2*(envelope M s-axis μ (s^2))=
    (M-s^2*axis μ (s^2))-(M-s^2*envelope M s) := by ring
  refine ⟨hE₀.1.sub hS₀.1,?_,?_,?_,?_,?_⟩
  · simp_rw [he]
    exact hS₂.1.sub hE₂.1
  · rw [integral_sub hE₀.1 hS₀.1,hE₀.2,hS₀.2]
    ring
  · simp_rw [he]
    rw [integral_sub hS₂.1 hE₂.1,hS₂.2,hE₂.2,hSecond]
    ring
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with s hs
    exact sub_nonneg.mpr (hEnv s hs)
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with s hs
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hEnv s hs))

end SKCold.Deficit
end
#print axioms SKCold.Deficit.stieltjes_baseline
#print axioms SKCold.Deficit.source_deficits_of_envelope
