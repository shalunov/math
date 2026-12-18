module

public import OddUnfrozenWeighted

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Finset
open scoped ENNReal Topology BigOperators
namespace Paper3.UnfrozenExist
open Paper3.Lap Paper3.Cut Paper3.Thermo UnfrozenLower
variable {n p : ℕ}
set_option maxHeartbeats 1000000

def turnEquiv (s : Spin n) : Paths n ≃ᵐ Paths n where
  toFun := turns s
  invFun := turns s
  left_inv w := by
    funext i
    cases hs : s i <;> simp [turns,hs]
    exact Paper3.Lap.involution _
  right_inv w := by
    funext i
    cases hs : s i <;> simp [turns,hs]
    exact Paper3.Lap.involution _
  measurable_toFun := turns_meas s
  measurable_invFun := turns_meas s

def calmClip (n p : ℕ) (L Γ r δ : ℝ) (g : Couplings n p) : ℝ :=
  witnessIntegral (calmTilt n p L Γ r) (clipKernel n p L δ) Set.univ g

def clipPairMean (n p : ℕ) (L δ : ℝ) (w v : Paths n) : ℝ :=
  pairKernelAvg (disorder n p) (clipKernel n p L δ) w v

theorem clipPairMean_sym (n p : ℕ) (L δ : ℝ) (w v : Paths n) :
    clipPairMean n p L δ w v = clipPairMean n p L δ v w := by
  unfold clipPairMean pairKernelAvg
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

theorem clipPairMean_bound {L : ℝ} (hL : 0≤L) (δ : ℝ) (w v : Paths n) :
    0≤clipPairMean n p L δ w v ∧ clipPairMean n p L δ w v≤(uniformClip n L δ)^2 :=
  pairKernelAvg_bounds _ (clip_joint_meas L δ) (Real.exp_nonneg _)
    (fun z => uniform_clip_bounds hL δ z.1 z.2) w v

theorem calmClip_pos_dom {L Γ r δ : ℝ} (hn : 0<n) (hL : 0<L) (hΓ : 0≤Γ)
    (hr : 0<r) (g : Couplings n p) :
    0≤calmClip n p L Γ r δ g ∧
      calmMass n p L Γ r * calmClip n p L Γ r δ g ≤ piece L Γ g (calmSet n r) := by
  have hM := zero_lt_one.trans_le (calmMass_ge_one (p:=p) hn hL.le hΓ hr)
  have := calmTilt_probability hL.le hΓ hM
  have := bare_fin hL.le hΓ
  constructor
  · exact (witnessIntegral_bounds _ _ Set.univ (clip_joint_meas L δ) _ (Real.exp_nonneg _)
      (fun z => uniform_clip_bounds hL.le δ z.1 z.2) g).1
  · rw [calmClip,witnessIntegral,setIntegral_univ,calmTilt_integral hL.le hM,mul_div_cancel₀ _ hM.ne']
    unfold piece
    apply integral_mono_of_nonneg
    · exact ae_of_all _ fun w => mul_nonneg (Real.exp_nonneg _) (clipWeight_bounds L δ w g).1
    · exact (reward_integrable g hL.le hΓ).integrableOn
    · apply ae_of_all
      intro w
      unfold clipKernel clipWeight
      dsimp only
      split
      · unfold Lap.weight oneActionVar
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        linarith
      · rw [mul_zero]
        exact Real.exp_nonneg _

theorem calmClip_integrables {L Γ r δ : ℝ} (hn : 0<n) (hL : 0<L) (hΓ : 0≤Γ)
    (hr : 0<r) :
    Measurable (calmClip n p L Γ r δ) ∧
    Integrable (calmClip n p L Γ r δ) (disorder n p) ∧
    Integrable (fun g => (calmClip n p L Γ r δ g)^2) (disorder n p) := by
  have hM := zero_lt_one.trans_le (calmMass_ge_one (p:=p) hn hL.le hΓ hr)
  have := calmTilt_probability hL.le hΓ hM
  have hm : Measurable (calmClip n p L Γ r δ) :=
    witnessIntegral_meas _ _ _ (clip_joint_meas L δ)
  have hb (g : Couplings n p) : 0≤calmClip n p L Γ r δ g ∧
      calmClip n p L Γ r δ g ≤ uniformClip n L δ :=
    witnessIntegral_bounds (calmTilt n p L Γ r) (clipKernel n p L δ) Set.univ (clip_joint_meas (n:=n) (p:=p) L δ)
      _ (Real.exp_nonneg _) (fun z => uniform_clip_bounds hL.le δ z.1 z.2) g
  refine ⟨hm,?_,?_⟩
  · apply Integrable.of_bound hm.aestronglyMeasurable (uniformClip n L δ)
    exact ae_of_all _ fun g => by
      rw [Real.norm_of_nonneg (hb g).1]
      exact (hb g).2
  · apply Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable ((uniformClip n L δ)^2)
    apply ae_of_all
    intro g
    change ‖(calmClip n p L Γ r δ g)^2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hb g).1 (hb g).2 2

theorem calmClip_first {L Γ r δ : ℝ} (hn : 0<n) (hL : 0<L) (hΓ : 0≤Γ)
    (hr : 0<r) (hδ : 0≤δ) :
    1-Real.exp (-(n:ℝ)*δ^2/L^2) ≤ (∫ g, calmClip n p L Γ r δ g ∂disorder n p) := by
  have hM := zero_lt_one.trans_le (calmMass_ge_one (p:=p) hn hL.le hΓ hr)
  have := calmTilt_probability hL.le hΓ hM
  have h := witnessIntegral_first (calmTilt n p L Γ r) (disorder n p) (clipKernel n p L δ) Set.univ
    (clip_joint_meas L δ) (uniformClip n L δ) _
    (fun z => uniform_clip_bounds hL.le δ z.1 z.2) (clipped_weight_mean_lower hL hδ)
  simpa only [calmClip,probReal_univ,mul_one] using h

theorem finite_avg_lift {X ι : Type*} [MeasurableSpace X] [Fintype ι] (μ : Measure X)
    (f B : X → ℝ) (G : ι → X → ℝ) (C : ℝ) (hC : C ≠ 0)
    (hcard : (Fintype.card ι:ℝ)=C) (hG : ∀ s, Integrable (G s) μ)
    (hI : ∀ s, (∫ w, G s w ∂μ) = ∫ w, f w ∂μ)
    (hB : Integrable B μ) (h : ∀ w, (∑ s, G s w)/C ≤ B w) :
    (∫ w, f w ∂μ) ≤ ∫ w, B w ∂μ := by
  have hi : Integrable (fun w => (∑ s, G s w)/C) μ :=
    (integrable_finsetSum Finset.univ (fun s _ => hG s)).div_const C
  calc
    _ = (∑ s, ∫ w, G s w ∂μ)/C := by
      simp only [hI,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hcard,mul_div_cancel_left₀ _ hC]
    _ = ∫ w, (∑ s, G s w)/C ∂μ := by
      rw [integral_div,integral_finsetSum Finset.univ (fun s _ => hG s)]
    _ ≤ _ := integral_mono hi hB h

theorem clipPairMean_meas (n p : ℕ) (L δ : ℝ) :
    Measurable (fun z : Paths n × Paths n => clipPairMean n p L δ z.1 z.2) :=
  measurable_pairKernelAvg (disorder n p) (clip_joint_meas L δ)

theorem clipPairMean_pointbound {L δ : ℝ} (hn : 0<n) (hL : 0<L) (hδ : 0≤δ)
    (hguard : ∀ q ∈ Set.Icc (0:ℝ) 1, ∀ k, 0≤k → k≤L^2*q^p/2 →
      High.cap L k δ ≤ High.rate q) (w v : Paths n) :
    (∑ s : Spin n, clipPairMean n p L δ (turns s w) v) / (2:ℝ)^n ≤
       ((n:ℝ)+1)*((jumps w:ℝ)+1)*((jumps v:ℝ)+1) :=
  clipped_full_sign_average hn hL hδ w v hguard

section
attribute [local irreducible] calmTilt calmMass clipPairMean

theorem calmTilt_pairAvg_bound {L Γ r δ : ℝ} (hn : 0<n) (hL : 0<L) (hΓ : 0≤Γ)
    (hr : 0<r) (hδ : 0≤δ)
    (hguard : ∀ q ∈ Set.Icc (0:ℝ) 1, ∀ k, 0≤k → k≤L^2*q^p/2 →
      High.cap L k δ ≤ High.rate q) (v : Paths n) :
    (∫ w, clipPairMean n p L δ w v ∂calmTilt n p L Γ r) ≤
       ((n:ℝ)+1)*((jumps v:ℝ)+1)*((n:ℝ)*jumpCost L Γ+2) := by
  let ν : Measure (Paths n) := calmTilt n p L Γ r
  let F : Paths n → ℝ := fun w => clipPairMean n p L δ w v
  let G : Spin n → Paths n → ℝ := fun s w => F (turns s w)
  let D := ((n:ℝ)+1)*((jumps v:ℝ)+1)
  have hD : 0≤D := by unfold D; positivity
  have hM : 1≤calmMass n p L Γ r := calmMass_ge_one hn hL.le hΓ hr
  have := calmTilt_probability hL.le hΓ (zero_lt_one.trans_le hM)
  have hJ := calmTilt_jump_mean hL.le hΓ hM
  have hi : Measurable F :=
    (clipPairMean_meas n p L δ).comp (measurable_id.prodMk measurable_const)
  have hf (s : Spin n) : Integrable (G s) ν := by
    apply Integrable.of_bound (hi.comp (turns_meas s)).aestronglyMeasurable ((uniformClip n L δ)^2)
    apply ae_of_all
    intro w
    change ‖clipPairMean n p L δ (turns s w) v‖ ≤ _
    rw [Real.norm_of_nonneg (clipPairMean_bound hL.le δ (turns s w) v).1]
    exact (clipPairMean_bound hL.le δ (turns s w) v).2
  have he (s : Spin n) : (∫ w, G s w ∂ν) = ∫ w, F w ∂ν := by
    have ht : MeasurePreserving (turnEquiv s) ν ν := calmTilt_turn (n:=n) (p:=p) hL.le hΓ r s
    exact ht.integral_comp' F
  have hc : (Fintype.card (Spin n):ℝ)=(2:ℝ)^n := by rw [card_spin,Nat.cast_pow,Nat.cast_ofNat]
  let B : Paths n → ℝ := fun w => D*((jumps w:ℝ)+1)
  have hB : Integrable B ν := hJ.1.const_mul D
  have hp (w : Paths n) : (∑ s, G s w)/(2:ℝ)^n ≤ B w := by
    have hl := clipPairMean_pointbound hn hL hδ hguard w v
    exact hl.trans_eq (by unfold B D; ring)
  have h := finite_avg_lift ν F B G ((2:ℝ)^n) (by positivity) hc hf he hB hp
  change _ ≤ D*_
  apply h.trans
  dsimp only [B]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hJ.2 hD

end

theorem calmClip_second_exact {L Γ r δ : ℝ} (hn : 0<n) (hL : 0<L) (hΓ : 0≤Γ)
    (hr : 0<r) :
    (∫ g, (calmClip n p L Γ r δ g)^2 ∂disorder n p) =
      ∫ v, (∫ w, clipPairMean n p L δ w v ∂calmTilt n p L Γ r) ∂calmTilt n p L Γ r := by
  let ν := calmTilt n p L Γ r
  let γ := disorder n p
  let K := clipKernel n p L δ
  let J := fun z : (Paths n × Paths n) × Couplings n p => K (z.1.1,z.2)*K (z.1.2,z.2)
  have := calmTilt_probability hL.le hΓ (zero_lt_one.trans_le (calmMass_ge_one (p:=p) hn hL.le hΓ hr))
  have hK : Measurable K := clip_joint_meas L δ
  have hmJ : Measurable J :=
    (hK.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hK.comp (measurable_fst.snd.prodMk measurable_snd))
  have hb (z : Paths n × Couplings n p) : 0≤K z ∧ K z≤uniformClip n L δ :=
    uniform_clip_bounds hL.le δ z.1 z.2
  have hi : Integrable J ((ν.prod ν).prod γ) := by
    apply Integrable.of_bound hmJ.aestronglyMeasurable ((uniformClip n L δ)^2)
    apply ae_of_all
    intro z
    change ‖K (z.1.1,z.2)*K (z.1.2,z.2)‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (hb _).1 (hb _).1),pow_two]
    exact mul_le_mul (hb _).2 (hb _).2 (hb _).1 (Real.exp_nonneg _)
  have hJ (g : Couplings n p) : (calmClip n p L Γ r δ g)^2 = ∫ z, J (z,g) ∂ν.prod ν := by
    unfold calmClip witnessIntegral
    rw [setIntegral_univ,pow_two]
    exact (integral_prod_mul (fun w => K (w,g)) (fun w => K (w,g))).symm
  simp_rw [hJ]
  rw [← integral_integral_swap (f:=fun z g => J (z,g)) hi]
  change (∫ z : Paths n × Paths n, clipPairMean n p L δ z.1 z.2 ∂ν.prod ν) = _
  exact integral_prod_symm _ hi.integral_prod_left

theorem calmClip_second {L Γ r δ : ℝ} (hn : 0<n) (hL : 0<L) (hΓ : 0≤Γ)
    (hr : 0<r) (hδ : 0≤δ)
    (hguard : ∀ q ∈ Set.Icc (0:ℝ) 1, ∀ k, 0≤k → k≤L^2*q^p/2 →
      High.cap L k δ ≤ High.rate q) :
    (∫ g, (calmClip n p L Γ r δ g)^2 ∂disorder n p) ≤
      ((n:ℝ)+1)*((n:ℝ)*jumpCost L Γ+2)^2 := by
  rw [calmClip_second_exact hn hL hΓ hr]
  have hM : 1≤calmMass n p L Γ r := calmMass_ge_one hn hL.le hΓ hr
  have := calmTilt_probability hL.le hΓ (zero_lt_one.trans_le hM)
  have hJ := calmTilt_jump_mean hL.le hΓ hM
  let C := (n:ℝ)*jumpCost L Γ+2
  let D := ((n:ℝ)+1)*C
  have hD : 0≤D := by unfold D C; positivity [jumpCost_nn L Γ]
  have h := integral_mono_of_nonneg (μ:=calmTilt n p L Γ r)
    (ae_of_all _ fun v => integral_nonneg fun w => (clipPairMean_bound hL.le δ w v).1)
    (hJ.1.const_mul D) (ae_of_all _ fun v => by
      have h := calmTilt_pairAvg_bound hn hL hΓ hr hδ hguard v
      exact h.trans_eq (by unfold D C; ring))
  rw [integral_const_mul] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hJ.2 hD).trans_eq (by unfold D C; ring))

#print axioms calmClip_pos_dom
#print axioms calmClip_first
#print axioms calmClip_second

end Paper3.UnfrozenExist
