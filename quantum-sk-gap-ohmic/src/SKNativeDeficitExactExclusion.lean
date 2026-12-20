module
public import SKNativeDeficitEnvelopeAllowances
public import SKNativeDeficitRationalTests
public import SKNativePhysicalDeficitStieltjes
public import SKFockPhysicalFixedPointThirdWard
public import SKNativeEnhancedThresholdJoins

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Marked SKCold.R102Threshold
open scoped ENNReal Classical
namespace SKCold.Deficit

/-- The exact two arithmetic outputs consumed from the independent
integer-grid certificate, separated from the actual physical estimates. -/
def SourceDeficitCertificate : Prop :=
  (∀ M : ℝ,0<M → 0≤D0 M → 0≤D2 M → M∈Icc (5.55165:ℝ) 5.60390) ∧
  (∀ M : ℝ,M∈Icc (5.55165:ℝ) 5.60390 →
    0<kLower M ∧ 0<LUpper M ∧ c M<a M ∧ (D0 M<I0 M ∨ D2 M<I2 M))

private theorem integrable_moment_below_five {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h5 : Integrable (fun w : ℝ=>|w|^5) μ) (p : ℕ) (hp : p≤5) :
    Integrable (fun w : ℝ=>|w|^p) μ := by
  refine ((integrable_const (1:ℝ)).add h5).mono'
    (continuous_abs.measurable.pow_const p).aestronglyMeasurable
    (Eventually.of_forall fun w=>?_ )
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
  change |w|^p≤1+|w|^5
  rcases le_total |w| 1 with h|h
  · exact (pow_le_one₀ (abs_nonneg _) h).trans (le_add_of_nonneg_right (pow_nonneg (abs_nonneg w) _))
  · exact (pow_le_pow_right₀ h hp).trans (by linarith)

private theorem physical_root_at_defect {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hp : ∀ᵐ w ∂μ,0<w) (hχ : Integrable (fun w=>2/w) μ) (hCap : (∫ w,2/w ∂μ)≤1)
    {M s h : ℝ} (hM : 0<M) (hH : 0≤h)
    (he : h=(axis μ (s^2)/(1+(axis μ (s^2))^2))⁻¹-2-s^2/M) :
    axis μ (s^2)=root (s^2/M+h) :=
  let hs := positive_axis_le_static hp hχ (sq_nonneg s)
  physical_log_root hs.1 (hs.2.trans hCap) hM (sq_nonneg s) hH he

/-- Mathematical endgame at the literal test field, independent of how
the original model's single spectral law and exact source Ward package
are produced. No regularity on cutoffs is hidden here. -/
theorem exact_source_spectral_exclusion
    (cert : SourceDeficitCertificate) (μ σ : Measure ℝ)
    [IsProbabilityMeasure μ] [IsFiniteMeasure σ]
    (hp : ∀ᵐ w ∂μ,0<w) (hs : ∀ᵐ w ∂σ,0<w)
    (hχ : Integrable (fun w=>2/w) μ) (hCap : (∫ w,2/w ∂μ)≤1)
    (hi : Integrable (Passive.line μ)) (hc : Continuous (Passive.line μ))
    (hb : ∀ t,‖Passive.line μ t‖≤1)
    (h5 : Integrable (fun w : ℝ=>|w|^5) μ)
    (h₂ : (∫ w,w^2 ∂μ)=4*G)
    (h₃ : 2*moment μ 3=4*G*(2*moment μ 1)+16*G*(∫ t,(Passive.line μ t)^2))
    (h₅ : 2*moment μ 5≤(16*G^2+16*G)*(2*moment μ 1)+
      (128*G^2+192*G)*(∫ t,(Passive.line μ t)^2)+
      64*G*(∫ t,Passive.line μ t*(∫ u,Passive.line μ u*Passive.line μ (-t-u))))
    (hP : ∀ z : ℝ,0≤z → (∫ w,w^2/(w^2+z) ∂σ)=axis μ z/(1+(axis μ z)^2)) : False := by
  let M := 2*moment μ 1
  let N := 2*moment μ 3
  let P := 2*moment μ 5
  let κ := N/M^2-2
  let L := P/M^2-M-N^2/M^3
  let W (s : ℝ) := envelope M s-axis μ (s^2)
  have h1 := integrable_moment_below_five h5 1 (by decide)
  have h3 := integrable_moment_below_five h5 3 (by decide)
  have h2I : Integrable (fun w : ℝ=>w^2) μ := by
    simpa only [sq_abs] using integrable_moment_below_five h5 2 (by decide)
  have hM : 0<M := by
    have hpos : 0<moment μ 1 := by
      apply (integral_pos_iff_support_of_nonneg_ae _ h1).mpr
      · have hU : 0<μ univ := by rw [measure_univ]; exact zero_lt_one
        exact hU.trans_le (measure_mono_ae (hp.mono fun w hw _=>
          (pow_pos (abs_pos.mpr hw.ne') 1).ne'))
      · exact Eventually.of_forall fun w=>pow_nonneg (abs_nonneg _) _
    unfold M
    positivity
  have hFirst : firstSum μ=M := by
    unfold firstSum M moment
    congr 1
    apply integral_congr_ae
    filter_upwards [hp] with w hw
    simp only [pow_one,abs_of_pos hw]
  have hEnv := source_baseline_envelope hp hs hχ hCap h1 h3 h5 hP hM
  obtain ⟨hW0,hW2,e0,e2,hn0,hn2⟩ := source_deficits_of_envelope (Γ:=g) hp h2I hM hFirst h₂ hEnv
  have he0 : (∫ s,W s ∂half)=D0 M := by
    unfold D0 r
    exact e0
  have he2 : (∫ s,s^2*W s ∂half)=D2 M := by
    unfold D2 r
    rw [e2,pow_succ (Real.sqrt M) 2,Real.sq_sqrt hM.le]
    unfold G
    ring
  rw [he0] at hn0
  rw [he2] at hn2
  obtain ⟨hk₀,hL₀,hAC,hContr⟩ := cert.2 M (cert.1 M hM hn0 hn2)
  obtain ⟨hQlo,hQhi,hThi⟩ := source_Q_T_from_envelope hp hχ hCap hi hc hb hM hEnv
  obtain ⟨hk,hK,hL⟩ := r102_ward_allowances hM hk₀ hQlo hQhi hThi h₃ h₅
  have hkPos : 0<κ := hk₀.trans_le hk
  have hKPos : 0<kUpper M := hkPos.trans_le hK
  have hkRaw : 0<N-2*M^2 := by
    apply (div_pos_iff_of_pos_right (sq_pos_of_pos hM)).mp
    rw [sub_div,mul_div_cancel_right₀ _ (sq_pos_of_pos hM).ne']
    exact hkPos
  have ha : 0<a M := Real.sqrt_pos.mpr (div_pos hL₀ hk₀)
  have hb' : 0<b M := Real.sqrt_pos.mpr (by positivity)
  have hc' : 0<c M := Real.sqrt_pos.mpr (by positivity)
  have ha₂ : (a M)^2=LUpper M/kLower M := Real.sq_sqrt (div_nonneg hL₀.le hk₀.le)
  have hb₂ : (b M)^2=2*M := Real.sq_sqrt (by positivity)
  have hc₂ : (c M)^2=(2+kUpper M)*M := Real.sq_sqrt (by positivity)
  have hBC : b M<c M := by
    by_contra! h
    have hsq := pow_le_pow_left₀ hc'.le h 2
    rw [hb₂,hc₂] at hsq
    nlinarith only [hsq,mul_pos hKPos hM]
  have htest (s : ℝ) (hs₀ : 0<s) : physicalTest M s≤W s := by
    let H := (axis μ (s^2)/(1+(axis μ (s^2))^2))⁻¹-2-s^2/M
    obtain ⟨hLn,hLo,hHi⟩ := proper_weighted_jensen hp hs h1 h3 h5 hP hM hkRaw (sq_pos_of_pos hs₀)
    change 0≤L at hLn
    change κ*s^2/(s^2+L/κ)≤H at hLo
    change H≤κ at hHi
    have hAa : L/κ≤(a M)^2 := by
      rw [ha₂]
      exact (div_le_div_of_nonneg_right hL hkPos.le).trans
        (div_le_div_of_nonneg_left hL₀.le hk₀ hk)
    have hD : 0<s^2+L/κ := by positivity
    have hq : kLower M*s^2/(s^2+(a M)^2)≤H := by
      refine le_trans ?_ hLo
      exact (div_le_div_of_nonneg_left (by positivity : 0≤kLower M*s^2) hD (add_le_add le_rfl hAa)).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk (sq_nonneg s)) hD.le)
    have hH : 0≤H := (by positivity : 0≤kLower M*s^2/(s^2+(a M)^2)).trans hq
    have hRoot := physical_root_at_defect hp hχ hCap hM hH rfl
    have h := root_increment_physical_test hM hs₀ hk₀ ha hb' hc' hH hq (hHi.trans hK) hb₂ hc₂
    have hE : physicalTest M s=
        kLower M*M^2*s^2/((s^2+(a M)^2)*(s^2+(b M)^2)*(s^2+(c M)^2))+
          3*kLower M*M^4*s^2/((s^2+(a M)^2)*(s^2+(c M)^2)^4) := by
      unfold physicalTest triplePole mixPole pole
      ring
    rw [hE]
    unfold W envelope
    rwa [hRoot]
  obtain ⟨hi₀,hi₂,hiE₀,hiE₂⟩ := exact_r102_test_integrals ha hb' hc'
    (hBC.trans hAC).ne' hAC.ne' hBC.ne
  have hPos : ∀ᵐ s ∂half,0<s := ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))
  have hc0 := integral_mono_ae hi₀ hW0 (hPos.mono fun s hs=>htest s hs)
  have hc2 := integral_mono_ae hi₂ hW2 (hPos.mono fun s hs=>mul_le_mul_of_nonneg_left (htest s hs) (sq_nonneg s))
  change (∫ s,physicalTest M s ∂half)≤∫ s,W s ∂half at hc0
  change (∫ s,s^2*physicalTest M s ∂half)≤∫ s,s^2*W s ∂half at hc2
  rw [hiE₀,he0] at hc0
  rw [hiE₂,he2] at hc2
  exact hContr.elim (not_lt_of_ge hc0) (not_lt_of_ge hc2)

end SKCold.Deficit
end
#print axioms SKCold.Deficit.exact_source_spectral_exclusion
