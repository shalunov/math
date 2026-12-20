module
public import SKNativeDeficitLorentz
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Fourier.Inversion

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped FourierTransform Convolution ENNReal Classical
namespace SKCold.Deficit

private theorem integrable_even_half {f : ℝ→ℝ} (he : ∀ s,f (-s)=f s)
    (hf : Integrable f half) : Integrable f := by
  have hIic : IntegrableOn f (Iic (0:ℝ)) := by
    rw [←Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ=>-x := (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def,he,neg_preimage,neg_Iic,neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hf
  have hh := hIic.union (show IntegrableOn f (Ioi (0:ℝ)) volume from hf)
  simpa only [Iic_union_Ioi,integrableOn_univ] using hh

private theorem integral_even_half {f : ℝ→ℝ} (he : ∀ s,f (-s)=f s) :
    (∫ x,f x)=2*∫ x,f x ∂half := by
  calc
    _ = ∫ x,f |x| := by
      apply integral_congr_ae
      refine Eventually.of_forall fun x=>?_
      change f x=f |x|
      rcases le_total 0 x with hx|hx
      · rw [abs_of_nonneg hx]
      · rw [abs_of_nonpos hx,he]
    _ = _ := integral_comp_abs

private theorem integral_odd_zero {f : ℝ→ℝ} (hf : ∀ x,f (-x)= -f x) :
    (∫ x,f x)=0 := by
  have h := integral_neg_eq_self f volume
  simp_rw [hf,integral_neg] at h
  linarith only [h]

/-- Literal conversion between the source's ordinary angular frequency
and mathlib's 2π-normalized Fourier frequency (no effective units). -/
theorem physical_fourier_axis {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hp : ∀ᵐ w ∂μ,0<w) (hi : Integrable (Passive.line μ)) (x : ℝ) :
    𝓕 (fun t=>(Passive.line μ t:ℂ)) x=(axis μ ((2*Real.pi*x)^2):ℂ) := by
  let C := Passive.line μ
  let a := 2*Real.pi*x
  let I (t : ℝ) : ℂ := Complex.exp ((↑(-a*t):ℂ)*Complex.I)*(C t:ℂ)
  have hCe (t : ℝ) : C (-t)=C t := by unfold C Passive.line; simp_rw [abs_neg]
  have hM : Integrable I := by
    refine hi.mono (by
      exact ((Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable.mul hi.ofReal.aestronglyMeasurable)) ?_
    refine Eventually.of_forall fun t=>?_
    unfold I
    rw [norm_mul,Complex.norm_real,Complex.norm_exp,Complex.mul_I_re,Complex.ofReal_im,
      neg_zero,Real.exp_zero,one_mul]
  have hF : 𝓕 (fun t=>(C t:ℂ)) x=∫ t,I t := by
    rw [Real.fourier_eq']
    apply integral_congr_ae
    refine Eventually.of_forall fun t=>?_
    unfold I a
    change Complex.exp ((↑(-2*Real.pi*inner ℝ t x):ℂ)*Complex.I) • (C t:ℂ)=_
    have hangle : -2*Real.pi*inner ℝ t x=-(2*Real.pi*x)*t := by
      rw [Real.inner_apply]
      ring
    rw [smul_eq_mul,hangle]
  rw [hF]
  apply Complex.ext
  · rw [←RCLike.re_eq_complex_re,←integral_re hM]
    simp only [RCLike.re_eq_complex_re]
    have hE (t : ℝ) : (I t).re=Real.cos (a*t)*C t := by
      unfold I
      rw [Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,mul_zero,sub_zero,
        Complex.exp_re,Complex.mul_I_re,Complex.mul_I_im,Complex.ofReal_im,Complex.ofReal_re,
        neg_zero,Real.exp_zero,one_mul,neg_mul,Real.cos_neg]
    simp_rw [hE,Complex.ofReal_re]
    have hh := (Transfer.spectral_integral hp hi).2.2 a
    exact hh
  · change (∫ t,I t).im=0
    rw [←RCLike.im_eq_complex_im,←integral_im hM]
    simp only [RCLike.im_eq_complex_im]
    apply integral_odd_zero
    intro t
    have hE (u : ℝ) : (I u).im=Real.sin (-a*u)*C u := by
      unfold I
      rw [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add,
        Complex.exp_im,Complex.mul_I_re,Complex.mul_I_im,Complex.ofReal_im,Complex.ofReal_re,
        neg_zero,Real.exp_zero,one_mul]
    rw [hE,hE,hCe,mul_neg,Real.sin_neg,neg_mul]

theorem half_transform_powers {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hp : ∀ᵐ w ∂μ,0<w) (hχ : Integrable (fun w=>2/w) μ)
    {j : ℕ} (hj : 1≤j) :
    Integrable (fun s=>axis μ (s^2)^j) half ∧
    Integrable (fun s=>axis μ (s^2)^j) := by
  have hb (s : ℝ) : 0≤axis μ (s^2) ∧ axis μ (s^2)≤∫ w,2/w ∂μ := by
    have hS : Integrable (fun w=>2*w/(w^2+s^2)) μ := by
      refine hχ.mono' ((measurable_const.mul measurable_id).div
        ((measurable_id.pow_const 2).add measurable_const)).aestronglyMeasurable ?_
      filter_upwards [hp] with w hw
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      apply (div_le_div_iff₀ (by positivity) hw).mpr
      nlinarith only [sq_nonneg s]
    refine ⟨integral_nonneg_of_ae (hp.mono fun w hw=>by positivity),integral_mono_ae hS hχ ?_⟩
    filter_upwards [hp] with w hw
    apply (div_le_div_iff₀ (by positivity) hw).mpr
    nlinarith only [sq_nonneg s]
  have hA₀ := (axis_half_mass μ hp).1
  have hMeas : AEStronglyMeasurable (fun s=>axis μ (s^2)^j) half := by
    have hM : Measurable (fun s=>axis μ (s^2)) := by
      unfold axis
      have hm : Measurable (fun p : ℝ×ℝ=>2*p.2/(p.2^2+p.1^2)) :=
        (measurable_const.mul measurable_snd).div
          ((measurable_snd.pow_const 2).add (measurable_fst.pow_const 2))
      exact hm.stronglyMeasurable.integral_prod_right'.measurable
    exact (hM.pow_const _).aestronglyMeasurable
  have hI : Integrable (fun s=>axis μ (s^2)^j) half := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
    refine (hA₀.mul_const ((∫ w,2/w ∂μ)^k)).mono' ?_ ?_
    · exact hMeas
    · refine Eventually.of_forall fun s=>?_
      rcases hb s with ⟨hs,hup⟩
      rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hs _),pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hup _) hs
  exact ⟨hI,integrable_even_half (fun s=>by rw [neg_sq]) hI⟩

private theorem angular_integral_of_fourier_inversion {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hp : ∀ᵐ w ∂μ,0<w) (hχ : Integrable (fun w=>2/w) μ)
    {j : ℕ} (hj : 1≤j) {F : ℝ→ℂ} (hF : Integrable F) (hFc : ContinuousAt F 0)
    (hEq : ∀ x,𝓕 F x=((axis μ ((2*Real.pi*x)^2)^j:ℝ):ℂ)) :
    F 0 = ((1/Real.pi)*(∫ s,axis μ (s^2)^j ∂half):ℝ) := by
  have hAll := (half_transform_powers hp hχ hj).2
  have hP : 0<2*Real.pi := by positivity
  have hFI : Integrable (𝓕 F) := (hAll.comp_mul_left' hP.ne').ofReal.congr
    (Eventually.of_forall fun x=>(hEq x).symm)
  rw [←hF.fourierInv_fourier_eq hFI hFc,Real.fourierInv_eq']
  simp only [inner_zero_right,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_smul]
  simp_rw [hEq]
  rw [integral_complex_ofReal]
  congr 1
  rw [Measure.integral_comp_mul_left (fun s=>axis μ (s^2)^j) (2*Real.pi),abs_of_pos (inv_pos.mpr hP),
    smul_eq_mul,integral_even_half (f:=fun s=>axis μ (s^2)^j) (fun s=>by rw [neg_sq])]
  field_simp

/-- Exact source factors of π and source convolution powers for the
same physical spectrum. Q and T here are computed on the genuine lag,
not on an auxiliary analytic envelope. -/
theorem physical_Q_T_fourier {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hp : ∀ᵐ w ∂μ,0<w) (hχ : Integrable (fun w=>2/w) μ)
    (hi : Integrable (Passive.line μ)) (hc : Continuous (Passive.line μ))
    (hb : ∀ t,‖Passive.line μ t‖≤1) :
    let C := Passive.line μ
    let Q := ∫ t,(C t)^2
    let T := ∫ t,C t*(∫ u,C u*C (-t-u))
    Q=(1/Real.pi)*(∫ s,axis μ (s^2)^2 ∂half) ∧
      T=(1/Real.pi)*(∫ s,axis μ (s^2)^3 ∂half) := by
  dsimp only
  let C := Passive.line μ
  let F (t : ℝ) : ℂ := C t
  let L := ContinuousLinearMap.mul ℂ ℂ
  let F₂ := F ⋆[L] F
  let F₃ := F ⋆[L] F₂
  have hF : Integrable F := hi.ofReal
  have hFc : Continuous F := Complex.continuous_ofReal.comp hc
  have hFb (t : ℝ) : ‖F t‖≤1 := by simpa only [F,Complex.norm_real,Real.norm_eq_abs] using hb t
  have hFb' : BddAbove (range fun t=>‖F t‖) := ⟨1,fun _ ⟨t,h⟩=>h ▸ hFb t⟩
  have hF₂ : Integrable F₂ := hF.integrable_convolution L hF
  have hF₃ : Integrable F₃ := hF.integrable_convolution L hF₂
  have hF₂c : Continuous F₂ := hFb'.continuous_convolution_right_of_integrable L hF hFc
  have hF₃c : Continuous F₃ := hFb'.continuous_convolution_left_of_integrable L hFc hF₂
  have hF₂Fourier (x : ℝ) : 𝓕 F₂ x=((axis μ ((2*Real.pi*x)^2)^2:ℝ):ℂ) := by
    rw [Real.fourier_mul_convolution_eq hF hF,physical_fourier_axis hp hi]
    rw [Complex.ofReal_pow]
    exact (pow_two _).symm
  have hF₃Fourier (x : ℝ) : 𝓕 F₃ x=((axis μ ((2*Real.pi*x)^2)^3:ℝ):ℂ) := by
    rw [Real.fourier_mul_convolution_eq hF hF₂,physical_fourier_axis hp hi,hF₂Fourier]
    rw [Complex.ofReal_pow,Complex.ofReal_pow]
    exact (pow_succ' _ 2).symm
  have h₂ := angular_integral_of_fourier_inversion hp hχ (by decide : 1≤2) hF₂ hF₂c.continuousAt hF₂Fourier
  have h₃ := angular_integral_of_fourier_inversion hp hχ (by decide : 1≤3) hF₃ hF₃c.continuousAt hF₃Fourier
  have hF₂R (t : ℝ) : F₂ t=(∫ u,C u*C (t-u):ℝ) := by
    unfold F₂ convolution L
    simp_rw [ContinuousLinearMap.mul_apply',F,←Complex.ofReal_mul,integral_complex_ofReal]
  have hF₃R : F₃ 0=(∫ t,C t*(∫ u,C u*C (-t-u)):ℝ) := by
    unfold F₃ convolution L
    simp_rw [ContinuousLinearMap.mul_apply',F,hF₂R,zero_sub,←Complex.ofReal_mul,integral_complex_ofReal]
  have hZero : F₂ 0=(∫ t,(C t)^2:ℝ) := by
    rw [hF₂R]
    simp only [zero_sub,C,Passive.line,abs_neg,pow_two]
  exact ⟨Complex.ofReal_inj.mp (hZero.symm.trans h₂),Complex.ofReal_inj.mp (hF₃R.symm.trans h₃)⟩

end SKCold.Deficit
end
#print axioms SKCold.Deficit.physical_fourier_axis
#print axioms SKCold.Deficit.physical_Q_T_fourier
