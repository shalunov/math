module
public import SKNativeDeficitEnvelopeSchur
public import SKNativeDeficitFourierNormalize

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal Classical
namespace SKCold.Deficit

theorem positive_axis_le_static {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hp : ∀ᵐ w ∂μ,0<w) (hχ : Integrable (fun w=>2/w) μ) {z : ℝ} (hz : 0≤z) :
    0<axis μ z ∧ axis μ z≤∫ w,2/w ∂μ := by
  have hm : Measurable (fun w : ℝ=>2*w/(w^2+z)) :=
    (measurable_const.mul measurable_id).div ((measurable_id.pow_const 2).add measurable_const)
  have hB : ∀ᵐ w ∂μ,2*w/(w^2+z)≤2/w := by
    filter_upwards [hp] with w hw
    apply (div_le_div_iff₀ (by positivity) hw).mpr
    nlinarith only [hz]
  have hI : Integrable (fun w : ℝ=>2*w/(w^2+z)) μ := hχ.mono' hm.aestronglyMeasurable
    (by filter_upwards [hp,hB] with w hw h; rwa [Real.norm_eq_abs,abs_of_nonneg (by positivity)])
  refine ⟨?_,integral_mono_ae hI hχ hB⟩
  apply (integral_pos_iff_support_of_nonneg_ae _ hI).mpr
  · have hU : 0<μ univ := by rw [measure_univ]; exact zero_lt_one
    exact hU.trans_le (measure_mono_ae (hp.mono fun w hw _=>
      (div_pos (by positivity : 0<2*w) (by positivity : 0<w^2+z)).ne'))
  · exact hp.mono fun w hw=>by positivity

theorem physical_log_root {S M z h : ℝ} (hS : 0<S) (hS₁ : S≤1)
    (hM : 0<M) (hz : 0≤z) (hh : 0≤h)
    (he : h=(S/(1+S^2))⁻¹-2-z/M) : S=root (z/M+h) := by
  apply root_of_cap_reciprocal hS hS₁ (add_nonneg (div_nonneg hz hM.le) hh)
  rw [he]
  have hD : 0<1+S^2 := by positivity
  field_simp [hS.ne',hM.ne',hD.ne']
  ring

theorem source_baseline_envelope {μ σ : Measure ℝ} [IsProbabilityMeasure μ] [IsFiniteMeasure σ]
    (hp : ∀ᵐ w ∂μ,0<w) (hs : ∀ᵐ w ∂σ,0<w)
    (hχ : Integrable (fun w=>2/w) μ) (hCap : (∫ w,2/w ∂μ)≤1)
    (h1 : Integrable (fun w : ℝ=>|w|^1) μ)
    (h3 : Integrable (fun w : ℝ=>|w|^3) μ)
    (h5 : Integrable (fun w : ℝ=>|w|^5) μ)
    (hP : ∀ z : ℝ,0≤z → (∫ w,w^2/(w^2+z) ∂σ)=axis μ z/(1+(axis μ z)^2))
    (hM : 0<2*moment μ 1) :
    ∀ s : ℝ,0<s → axis μ (s^2)≤envelope (2*moment μ 1) s := by
  let M := 2*moment μ 1
  let ν := properWeight σ
  let t := squaredFrequency
  obtain ⟨hi₂,he₂,_,_,_,_⟩ :=
    proper_moments_from_physical hp h1 h3 h5 (fun z hz=>hP z hz.le)
  let _ : IsFiniteMeasure ν := properWeight_finite σ hi₂
  have ht : ∀ᵐ w ∂ν,0<t w :=
    (withDensity_absolutelyContinuous σ _).ae_le (hs.mono fun w hw=>sq_pos_of_pos hw)
  have htm : Measurable t := measurable_id.pow_const 2
  have hInv : Integrable (fun w=>1/t w) ν := by
    apply (properWeight_integrable_iff σ _).mpr
    refine (integrable_const 1).congr (hs.mono fun w hw=>?_)
    change (1:ℝ)=w^2*(1/w^2)
    field_simp [(sq_pos_of_pos hw).ne']
  have hmass : ν.real univ=M := by
    rw [←mul_one (ν.real univ),←smul_eq_mul,←integral_const,properWeight_integral]
    simpa only [mul_one,M,moment,sq_abs] using he₂
  have hSchur (x : ℝ) (hx : 0≤x) : stieltjes ν t x=axis μ x/(1+(axis μ x)^2) := by
    unfold stieltjes ν
    rw [properWeight_integral,←hP x hx]
    apply integral_congr_ae
    refine Eventually.of_forall fun w=>?_
    unfold t squaredFrequency
    change w^2*(1/(x+w^2))=w^2/(w^2+x)
    rw [mul_one_div,add_comm]
  have hSt : stieltjes ν t 0≤1/2 := by
    rw [hSchur 0 le_rfl,div_le_iff₀ (show 0<1+(axis μ 0)^2 by positivity)]
    nlinarith only [sq_nonneg (axis μ 0-1)]
  intro s hs₀
  have hz : 0<s^2 := sq_pos_of_pos hs₀
  have hrow := stieltjes_baseline ν t htm ht hInv hSt hmass hM hz
  rw [hSchur _ hz.le] at hrow
  let H := (axis μ (s^2)/(1+(axis μ (s^2))^2))⁻¹-2-s^2/M
  have hH : 0≤H := by unfold H; linarith only [hrow]
  obtain ⟨hS,hS₀⟩ := positive_axis_le_static hp hχ hz.le
  have he := physical_log_root hS (hS₀.trans hCap) hM hz.le hH rfl
  change axis μ (s^2)≤root (s^2/M)
  rw [he]
  have hl := root_increment_lower (div_pos hz hM) hH
  have hn : 0≤H/((2+s^2/M)*(2+s^2/M+H))+3*H/(2+s^2/M+H)^4 := by positivity
  linarith only [hl,hn]

theorem source_Q_T_from_envelope {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hp : ∀ᵐ w ∂μ,0<w) (hχ : Integrable (fun w=>2/w) μ) (hCap : (∫ w,2/w ∂μ)≤1)
    (hi : Integrable (Passive.line μ)) (hc : Continuous (Passive.line μ))
    (hb : ∀ t,‖Passive.line μ t‖≤1)
    {M : ℝ} (hM : 0<M) (hEnv : ∀ s : ℝ,0<s → axis μ (s^2)≤envelope M s) :
    let C := Passive.line μ
    let Q := ∫ t,(C t)^2
    let T := ∫ t,C t*(∫ u,C u*C (-t-u))
    2-32*Real.sqrt M/(15*Real.pi)≤Q ∧
      Q≤8*Real.sqrt M/(15*Real.pi) ∧ T≤12*Real.sqrt M/(35*Real.pi) := by
  dsimp only
  obtain ⟨hQ,hT⟩ := physical_Q_T_fourier hp hχ hi hc hb
  let S (s : ℝ) := axis μ (s^2)
  let E := envelope M
  have hE₁ := envelope_integral M hM 0
  have hE₂ := envelope_integral M hM 1
  have hE₃ := envelope_integral M hM 2
  norm_num at hE₁ hE₂ hE₃
  have hS₁ := (axis_half_mass μ hp).1
  have hS₂ := (half_transform_powers hp hχ (by decide : 1≤2)).1
  have hS₃ := (half_transform_powers hp hχ (by decide : 1≤3)).1
  have hAE : ∀ᵐ s ∂half,0<s := ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))
  have hE (s : ℝ) (hs : 0<s) : E s≤1 := by
    let u := s/(Real.sqrt M)
    have hu : 0≤u := div_nonneg hs.le (Real.sqrt_nonneg _)
    have hU : s^2/M=u^2 := by
      unfold u
      rw [div_pow,Real.sq_sqrt hM.le]
    change root (s^2/M)≤1
    rw [hU,rootCoord_sq hu]
    nlinarith only [rootCoord_relation u,mul_nonneg hu (rootCoord_pos u).le]
  have hS (s : ℝ) : 0<S s ∧ S s≤1 := by
    obtain ⟨hpos,hup⟩ := positive_axis_le_static hp hχ (sq_nonneg s)
    exact ⟨hpos,hup.trans hCap⟩
  have hDiff : (∫ s,2*S s-(S s)^2 ∂half)≤∫ s,2*E s-(E s)^2 ∂half := by
    apply integral_mono_ae ((hS₁.const_mul 2).sub hS₂) ((hE₁.1.const_mul 2).sub hE₂.1)
    filter_upwards [hAE] with s hs
    have he := hE s hs
    have hss := (hS s).2
    have hSE := hEnv s hs
    change 2*S s-(S s)^2≤2*E s-(E s)^2
    nlinarith only [mul_nonneg (sub_nonneg.mpr hSE) (show 0≤2-E s-S s by linarith)]
  have hPi : 0<Real.pi := Real.pi_pos
  rw [integral_sub (hS₁.const_mul 2) hS₂,integral_const_mul,
    integral_sub (hE₁.1.const_mul 2) hE₂.1,integral_const_mul,hE₁.2,hE₂.2] at hDiff
  have hFull : (∫ s,S s ∂half)=Real.pi := (axis_half_mass μ hp).2
  rw [hFull] at hDiff
  have hpowUp (j : ℕ) {fI : Integrable (fun s=>S s^j) half}
      {gI : Integrable (fun s=>E s^j) half} :
      (∫ s,S s^j ∂half)≤∫ s,E s^j ∂half := by
    apply integral_mono_ae fI gI
    filter_upwards [hAE] with s hs
    exact pow_le_pow_left₀ (hS s).1.le (hEnv s hs) _
  rw [hQ,hT]
  change 2-32*Real.sqrt M/(15*Real.pi)≤(1/Real.pi)*(∫ s,S s^2 ∂half) ∧
    (1/Real.pi)*(∫ s,S s^2 ∂half)≤8*Real.sqrt M/(15*Real.pi) ∧
      (1/Real.pi)*(∫ s,S s^3 ∂half)≤12*Real.sqrt M/(35*Real.pi)
  refine ⟨?_,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hPi
    calc
      _ = 2*Real.pi-32*Real.sqrt M/15 := by
        field_simp [hPi.ne']
      _ ≤ ∫ s,S s^2 ∂half := by linarith only [hDiff]
      _ = _ := by field_simp [hPi.ne']
  · have h := mul_le_mul_of_nonneg_left (hpowUp 2 (fI:=hS₂) (gI:=hE₂.1)) (one_div_nonneg.mpr hPi.le)
    refine h.trans_eq ?_
    rw [hE₂.2]
    field_simp [hPi.ne']
  · have h := mul_le_mul_of_nonneg_left (hpowUp 3 (fI:=hS₃) (gI:=hE₃.1)) (one_div_nonneg.mpr hPi.le)
    refine h.trans_eq ?_
    rw [hE₃.2]
    field_simp [hPi.ne']

end SKCold.Deficit
end
#print axioms SKCold.Deficit.source_baseline_envelope
#print axioms SKCold.Deficit.source_Q_T_from_envelope
