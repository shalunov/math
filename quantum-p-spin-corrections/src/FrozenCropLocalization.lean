module

public import FrozenCropLog
public import FrozenFeatureLocalization
public import ColdAssembly

@[expose] public section

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal Classical Topology
namespace Paper3.FrozenShort
open Paper3.Lap Paper3.Cut Paper3.Thermo Paper3.Interp
variable {n p : ℕ}

def cropPressure (n p : ℕ) (L Γ d e : ℝ) :=
  restricted n p L Γ (Paper3.OpenGlue.warmFeatureCrop p L d e)

def cropUpper (L Γ d e : ℝ) (p : ℕ) :=
  limsup (fun n => cropPressure n p L Γ d e) atTop

theorem crop_upper_bounded (p : ℕ) {L Γ d e : ℝ} (hL : 0<L) (hΓ : 0≤Γ) (hd : 0≤d) (he : 0≤e) :
    IsBoundedUnder (· ≤ ·) atTop (fun n => cropPressure n p L Γ d e) ∧
    IsBoundedUnder (· ≥ ·) atTop (fun n => cropPressure n p L Γ d e) := by
  obtain ⟨c,hc⟩ := (pressure_bounds p hL.le hΓ).1
  refine ⟨⟨c,eventually_map.mpr ?_⟩,⟨-Real.log 2,eventually_map.mpr ?_⟩⟩
  · filter_upwards [eventually_map.mp hc,eventually_gt_atTop (0:ℕ)] with n hcN hn
    exact (warm_crop_log_controls (p:=p) hn hL hΓ hd he).2.2.2.trans hcN
  · exact (eventually_gt_atTop (0:ℕ)).mono (fun n hn=>
      (warm_crop_log_controls (p:=p) hn hL hΓ hd he).2.2.1)

theorem zeroJumpPath_in_localization (hn : 0<n) (p : ℕ) {L b : ℝ} (hL : 0<L) (hb : 0<b)
    (x : Paper3.Spin n) : zeroJumpPath x∈(FrozenUpper.omitted n p L b)ᶜ := by
  have ha : active (zeroJumpPath x)=0 := by simp [active,zeroJumpPath,atom]
  have hF : Paper3.OpenGlue.bareFeatureMean p L (zeroJumpPath x) = FrozenUpper.physical_feature p x := by
    unfold Paper3.OpenGlue.bareFeatureMean
    simp_rw [zeroJumpPath_state]
    rw [integral_const]
    change L⁻¹ • (Paper3.UnfrozenUpper.clockMeasure L).real univ • _ = _
    rw [Paper3.UnfrozenUpper.clock_length hL.le,smul_smul,inv_mul_cancel₀ hL.ne',one_smul]
  change ¬(zeroJumpPath x∈mobile n b ∨ ‖FrozenUpper.meanFeature p L (zeroJumpPath x)‖^2<1-b)
  rw [← integrated_feature_eq,hF,FrozenUpper.feature_unit hn p x]
  intro h
  rcases h with hm|hf
  · change (n:ℝ)*b≤(active (zeroJumpPath x):ℝ) at hm
    rw [ha,Nat.cast_zero] at hm
    exact (not_le_of_gt (mul_pos (by exact_mod_cast hn) hb)) hm
  · norm_num at hf
    linarith

theorem localized_subset_crop (p : ℕ) (L b : ℝ) :
    (FrozenUpper.omitted n p L b)ᶜ ⊆ Paper3.OpenGlue.warmFeatureCrop p L b b := by
  intro w hw
  change ¬(w ∈ mobile n b ∨ ‖FrozenUpper.meanFeature p L w‖^2 < 1-b) at hw
  have ha : (active w:ℝ) < (n:ℝ)*b := lt_of_not_ge (fun hm=>hw (Or.inl hm))
  have hq : 1-b≤‖FrozenUpper.meanFeature p L w‖^2 := le_of_not_gt (fun he=>hw (Or.inr he))
  change (active w:ℝ)≤(n:ℝ)*b ∧ 1-‖Paper3.OpenGlue.bareFeatureMean p L w‖^2≤b
  rw [integrated_feature_eq]
  exact ⟨ha.le,by linarith⟩

theorem original_upper_le_closed_crop (p : ℕ) {L Γ b : ℝ} (hL : 0<L) (hΓ : 0≤Γ) (hb : 0<b)
    (hS : SamePressure L Γ p (fun n => (FrozenUpper.omitted n p L b)ᶜ)) :
    Paper3.upper L Γ p≤cropUpper L Γ b b p := by
  have hmon (n : ℕ) (hn : 0<n) : restricted n p L Γ ((FrozenUpper.omitted n p L b)ᶜ)≤
      cropPressure n p L Γ b b := by
    obtain ⟨hEpos,hEI,_,_⟩ := crop_log_controls (p:=p) hn hL hΓ _ (FrozenUpper.omitted_meas n p L b).compl
      (fun _=>true) (zeroJumpPath_in_localization hn p hL hb _)
    have hWI := (warm_crop_log_controls (p:=p) hn hL hΓ hb.le hb.le).2.1
    apply div_le_div_of_nonneg_right (integral_mono hEI hWI (fun g=>?_)) (Nat.cast_nonneg n)
    apply Real.log_le_log (hEpos g)
    exact setIntegral_mono_set (Paper3.reward_integrable g hL.le hΓ).integrableOn
      (ae_of_all _ (fun _=>(Real.exp_pos _).le)) (ae_of_all _ (localized_subset_crop p L b))
  have hW := (crop_upper_bounded p hL hΓ hb.le hb.le).1
  apply le_of_forall_pos_le_add
  intro ε hε
  apply limsup_le_of_le (pressure_bounds p hL.le hΓ).2.isCoboundedUnder_le
  have hh : Tendsto (fun n=>Paper3.pressure n p L Γ-
      restricted n p L Γ ((FrozenUpper.omitted n p L b)ᶜ)) atTop (𝓝 0) := by
    simpa only [neg_zero,neg_sub] using hS.neg
  filter_upwards [hh.eventually_lt_const (half_pos hε),eventually_gt_atTop (0:ℕ),
    eventually_lt_of_limsup_lt (show cropUpper L Γ b b p<cropUpper L Γ b b p+ε/2 by linarith) hW] with n hdiff hn hcrop
  linarith [hmon n hn]

/-- Only the literal crop-to-crop inequality and shorter-circle fractional upper remain
    external at this isolated composition interface. -/
theorem frozen_pressure_compose {β Γ L : ℝ} {M : ℕ} (hm : 2≤M) (hML : (M:ℝ)*L=2*β)
    (hL : 2*a<L) (hL' : L<4*a) (hΓ : 0≤Γ) (d e : ℕ→ℝ)
    (hd : ∀ p,0≤d p) (he : ∀ p,0≤e p) (hd0 : Tendsto d atTop (𝓝 0)) (he0 : Tendsto e atTop (𝓝 0))
    (hjoin : ∀ᶠ p in atTop, upper β Γ p≤((M:ℝ)/2-1)*Real.log 2 + ((M:ℝ)/2)*cropUpper L Γ (d p) (e p) p)
    (hfrac : ∀ᶠ p in atTop, cropUpper L Γ (d p) (e p) p≤
      L*a-Real.log 2+sSup (frozenValues L Γ p (2*a/L) (d p) (e p))) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ p : ℕ in atTop,
      (p:ℝ)*(upper β Γ p-(β*a-Real.log 2))≤frozen1 β Γ+ε :=
  FrozenUpper.transfer_upper_coefficient hm hML hjoin
    (shorter_circle_pressure_from_closed_sup hL hL' hΓ
      (fun p=>cropUpper L Γ (d p) (e p) p) d e hd he hd0 he0 hfrac)

end Paper3.FrozenShort
#print axioms Paper3.FrozenShort.original_upper_le_closed_crop
#print axioms Paper3.FrozenShort.frozen_pressure_compose
