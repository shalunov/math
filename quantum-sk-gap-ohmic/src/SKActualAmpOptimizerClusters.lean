module
public import SKLeftWickGrowth
public import SKOptimalLeftModulus
public import SKLogBudget
public import SKContactNets

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {β Γ t : ℝ} {n : ℕ} {D Y : Kern}

/-- The compensating constant Gaussian in the checked Pass8 Wick
budget gives a uniform bound at every mark. -/
theorem corrected_weak_amp_budget_finite (hg : 0 ≤ Γ) (hb : 0 < β)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hn : 0 < n) (K : Kern) :
    correctedPressure n Γ β t K ≤ correctedPressure n Γ β 1 K +
      (1-t^2)*β^2/4 := by
  have := free_prob hg hb n
  let C := (1-t^2)*(n*β^2/2)
  have ht : t^2 ≤ 1 := by simpa using pow_le_pow_left₀ ht0 ht1 2
  have hC : 0 ≤ C := mul_nonneg (sub_nonneg.mpr ht) (by positivity)
  have k := wick_budget (μ:=freeLoops n Γ β) (b:=localMark β K)
    (F:=exactAmpLoad (n:=n) β t) (G:=exactAmpLoad (n:=n) β 1)
    (local_tilt_tame β K n) (fun i => tame_mul (tame_const t) (site_tame β i))
    (fun i => tame_mul (tame_const 1) (site_tame β i)) hC
    (fun p q => by
      simp only [exactAmpLoad,one_mul,siteLoad]
      rw [show (∑ i : Bond n, (t*clockCoeff β p i)*(t*clockCoeff β q i)) =
        t^2*∑ i : Bond n, clockCoeff β p i*clockCoeff β q i by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => by ring),clockCoeff_product hn]
      have e := pow_le_pow_left₀ (norm_nonneg _) (cross_unit β p q) 2
      have v := mul_le_mul_of_nonneg_left e (show 0 ≤ (1-t^2)*(n*β^2/2) from hC)
      change ‖Rblock β p q‖^2 ≤ 1^2 at e
      unfold C at *
      nlinarith)
  have q := div_le_div_of_nonneg_right k (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  rw [sub_div] at q
  have hcost : C/2/n = (1-t^2)*β^2/4 := by
    have nn : (n:ℝ) ≠ 0 := by positivity
    unfold C
    field_simp [nn]
    ring
  rw [hcost] at q
  rw [exact_marked_amp_wick hn,exact_marked_amp_wick hn]
  linarith

theorem corrected_weak_amp_budget (hg : 0 ≤ Γ) (hb : 0 < β)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (K : Kern) :
    physicalF (Γ/t) (t*β) K ≤ physicalF Γ β K + (1-t^2)*β^2/4 := by
  apply le_of_tendsto_of_tendsto
    (physicalF_exact (div_nonneg hg ht0.le) (mul_pos ht0 hb) K)
    ((physicalF_exact hg hb K).add_const ((1-t^2)*β^2/4))
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← exact_marked_corrected_amp_rescale hg hb ht0 hn]
  exact corrected_weak_amp_budget_finite hg hb ht0.le ht1 hn K

theorem optimizer_base_norm_le_two (hg : 0 ≤ Γ) (hb : 0 < β)
    (y : Y ∈ optimizerSet β (physicalF Γ β) 0) : ‖Y‖ ≤ 2 := by
  have f := physicalF_exact hg hb
  have a := le_ciSup (contact_bdd hg hb f 0) (0:Kern)
  change contactValue _ _ _ _ = _ at y
  change contactValue _ _ 0 0 ≤ envelope _ _ 0 at a
  rw [← y] at a
  have b := corrected_lip hg hb f (shiftedMark (β^2/4) 0 Y) 0
  simp only [contactValue,shiftedMark,zero_add,smul_zero,norm_zero] at a
  rw [sub_zero,shiftedMark,zero_add,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at b
  by_contra! t
  have h : 0 < (β^2/4)*‖Y‖*(‖Y‖-2) := by positivity
  nlinarith

theorem amp_center_norm_le_two (hg : 0 ≤ Γ) (hb : 0 < β) (ht : 0 < t)
    (y : Y ∈ ampCenters Γ β t) : ‖Y‖ ≤ 2 :=
  optimizer_base_norm_le_two (div_nonneg hg ht.le) (mul_pos ht hb) y

def exactTrialAtAmp (Γ β t : ℝ) (Y : Kern) : ℝ :=
  contactValue (t*β) (physicalF (Γ/t) (t*β)) 0 Y

theorem exact_trial_at_amp_explicit (Γ β t : ℝ) (Y : Kern) :
    exactTrialAtAmp Γ β t Y =
      physicalF (Γ/t) (t*β) (ringField β t Y)-circleScale β t*‖Y‖^2 := by
  unfold exactTrialAtAmp contactValue shiftedMark ringField
  rw [zero_add,show (t*β)^2/4=circleScale β t by unfold circleScale; ring]

theorem exact_trial_at_one (Γ β : ℝ) (Y : Kern) :
    exactTrialAtAmp Γ β 1 Y = contactValue β (physicalF Γ β) 0 Y := by
  simp [exactTrialAtAmp]

theorem exact_amp_trial_uniform_near_one (hg : 0 ≤ Γ) (hb : 0 < β)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (y : ‖Y‖ ≤ 2) :
    |exactTrialAtAmp Γ β t Y-exactTrialAtAmp Γ β 1 Y| ≤
      9*(circleScale β 1-circleScale β t) := by
  let a := circleScale β 1
  let b := circleScale β t
  let Δ := a-b
  have hΔ : Δ=(1-t^2)*β^2/4 := by unfold Δ a b circleScale; ring
  have ht : t^2≤1 := by simpa using pow_le_pow_left₀ ht0.le ht1 2
  have hΔ0 : 0 ≤ Δ := by rw [hΔ]; positivity
  have dx : ‖ringField β t Y-ringField β 1 Y‖ = 2*Δ*‖Y‖ := by
    rw [ringField,ringField,← sub_smul,norm_smul,Real.norm_eq_abs]
    have e : 2*circleScale β t-2*circleScale β 1=-(2*Δ) := by unfold Δ a b; ring
    rw [e,abs_neg,abs_of_nonneg (by positivity)]
  let Xt := ringField β t Y
  let X1 := ringField β 1 Y
  have r := corrected_weak_amp_budget hg hb ht0 ht1 Xt
  have s := exact_corrected_weaker_same_mark hg hb ht0 ht1 Xt
  have h₁ := corrected_lip hg hb (physicalF_exact hg hb) Xt X1
  have h₂ := corrected_lip hg hb (physicalF_exact hg hb) X1 Xt
  change ‖Xt-X1‖ = _ at dx
  rw [dx] at h₁
  rw [norm_sub_rev,dx] at h₂
  have y2 := pow_le_pow_left₀ (norm_nonneg _) y 2
  have b1 := mul_le_mul_of_nonneg_left y (show 0 ≤ 2*Δ by positivity)
  have b2 := mul_le_mul_of_nonneg_left y2 hΔ0
  rw [exact_trial_at_amp_explicit,exact_trial_at_amp_explicit,div_one,one_mul]
  change |(physicalF (Γ/t) (t*β) Xt-b*‖Y‖^2)-(physicalF Γ β X1-a*‖Y‖^2)| ≤ 9*Δ
  rw [← hΔ] at r
  dsimp only [Δ] at r b1 b2 ⊢
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

/-- Genuine smaller-amplitude pressure optimizers are uniformly
approximate base optimizers as t tends to one from the left. -/
theorem actual_amp_center_base_deficit (hg : 0 ≤ Γ) (hb : 0 < β)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (y : Y ∈ ampCenters Γ β t) :
    envelope β (physicalF Γ β) 0-contactValue β (physicalF Γ β) 0 Y ≤
      18*(circleScale β 1-circleScale β t) := by
  have f := physicalF_exact hg hb
  have ft := physicalF_exact (div_nonneg hg ht0.le) (mul_pos ht0 hb)
  obtain ⟨Z,z⟩ := all_marks_attain hg hb f 0
  have a := abs_le.mp (exact_amp_trial_uniform_near_one hg hb ht0 ht1
    (amp_center_norm_le_two hg hb ht0 y))
  have b := abs_le.mp (exact_amp_trial_uniform_near_one hg hb ht0 ht1
    (optimizer_base_norm_le_two hg hb z))
  have r := le_ciSup (contact_bdd (div_nonneg hg ht0.le) (mul_pos ht0 hb) ft 0) Z
  change contactValue (t*β) (physicalF (Γ/t) (t*β)) 0 Y = _ at y
  change contactValue _ _ 0 Z ≤ envelope _ _ 0 at r
  rw [← y] at r
  change exactTrialAtAmp Γ β t Z ≤ exactTrialAtAmp Γ β t Y at r
  change contactValue β (physicalF Γ β) 0 Z = _ at z
  rw [exact_trial_at_one] at a b
  linarith [a.2,b.1]

/-- The exact actual optimizer correspondence is upper semicontinuous
in norm at amplitude one from the left, relative to the whole base
optimizer set. No phase uniqueness is invented by this conclusion. -/
theorem actual_amp_centers_near_base_set (hg : 0 ≤ Γ) (hb : 0 < β) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in 𝓝[<] (1:ℝ), ∀ Y ∈ ampCenters Γ β t,
      ∃ Z ∈ optimizerSet β (physicalF Γ β) 0, dist Y Z < ε := by
  obtain ⟨δ,hδ,away⟩ := away_gap hg hb (physicalF_exact hg hb) 0 he
  have hs := ((scale_deriv β).continuousAt.tendsto.const_sub (circleScale β 1)).const_mul 18
  have r := ((hs.mono_left (nhdsWithin_le_nhds (s:=Set.Iio (1:ℝ)))).eventually
    (gt_mem_nhds (show 18*(circleScale β 1-circleScale β 1)<5*δ by simpa using
      (by positivity : 0<5*δ))))
  have p : ∀ᶠ t in 𝓝[<] (1:ℝ), 0 < t :=
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)
  filter_upwards [r,p,eventually_mem_nhdsWithin] with t rt h0 h1
  intro Y y
  change t<1 at h1
  have c := actual_amp_center_base_deficit hg hb h0 h1.le y
  by_contra! g
  exact (lt_asymm rt ((away Y (fun Z z => g Z z)).trans_le c))

theorem actual_amp_centers_near_unique_base (hg : 0 ≤ Γ) (hb : 0 < β)
    (h : ∀ Y ∈ optimizerSet β (physicalF Γ β) 0, Y=D) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in 𝓝[<] (1:ℝ), ∀ Y ∈ ampCenters Γ β t, ‖Y-D‖ < ε := by
  refine (actual_amp_centers_near_base_set hg hb he).mono ?_
  intro t hY Y y
  obtain ⟨Z,z,b⟩ := hY Y y
  rwa [h Z z,dist_eq_norm] at b

/-- If the actual base optimizer is unique, bona fide LOCAL strict
scalar growth is enough for the full inverse-temperature left modulus.
No extra continuum amplitude recovery assumption is then needed. -/
theorem actual_left_field_quadratic_of_unique_local_growth (hg : 0 ≤ Γ) (hb : 0 < β)
    (uniq : ∀ Y ∈ optimizerSet β (physicalF Γ β) 0, Y=D)
    (l : ringFree Γ β (ringField β 1 D) ≤ physicalF Γ β (ringField β 1 D))
    {κ ρ : ℝ} (hk0 : 0 ≤ κ) (hk : β^2*κ<1) (hρ : 0 < ρ)
    (growth : ∀ X : Kern, ‖X-ringField β 1 D‖<ρ →
      ringFree Γ β X ≤ ringFree Γ β (ringField β 1 D) +
        inner ℝ (X-ringField β 1 D) D + κ*‖X-ringField β 1 D‖^2) :
    ActualLeftFieldQuadratic Γ β D := by
  let A := β^2/2
  let B := β^2*‖D‖
  let ε := (ρ/2)/(A+1)
  have he : 0 < ε := by unfold ε A; positivity
  have hA : 0 ≤ A := by unfold A; positivity
  have hAε : A*ε ≤ ρ/2 := by
    change A*((ρ/2)/(A+1)) ≤ ρ/2
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith
  have hs : Tendsto (fun t : ℝ => 1-t) (𝓝[<] (1:ℝ)) (𝓝 0) := by
    simpa using (((tendsto_id (x:=𝓝 (1:ℝ))).const_sub 1).mono_left
      (nhdsWithin_le_nhds (s:=Set.Iio 1)))
  have ht : ∀ᶠ t in 𝓝[<] (1:ℝ), 0 < t :=
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)
  have hB := (hs.const_mul B).eventually (gt_mem_nhds (show B*0 < ρ/2 by simpa using half_pos hρ))
  apply actual_left_field_quadratic_of_wick_growth hg hb l hk0 hk
  apply Eventually.frequently
  filter_upwards [ht,eventually_mem_nhdsWithin,hB,actual_amp_centers_near_unique_base hg hb uniq he]
    with t ht0 ht1 b q
  change t<1 at ht1
  obtain ⟨Y,y,_⟩ := amp_attains_upper hg hb ht0
  have f := ring_field_displacement_bound (Y:=Y) (D:=D) β ht0 ht1
  have w := mul_le_mul_of_nonneg_left (q Y y).le hA
  refine ⟨Y,y,growth _ ?_⟩
  change ‖ringField β t Y-ringField β 1 D‖ ≤ A*‖Y-D‖+B*(1-t) at f
  change B*(1-t)<ρ/2 at b
  linarith

end SK
end
end
#print axioms SK.corrected_weak_amp_budget_finite
#print axioms SK.corrected_weak_amp_budget
#print axioms SK.optimizer_base_norm_le_two
#print axioms SK.amp_center_norm_le_two
#print axioms SK.exact_trial_at_amp_explicit
#print axioms SK.exact_trial_at_one
#print axioms SK.exact_amp_trial_uniform_near_one
#print axioms SK.actual_amp_center_base_deficit
#print axioms SK.actual_amp_centers_near_base_set
#print axioms SK.actual_amp_centers_near_unique_base
#print axioms SK.actual_left_field_quadratic_of_unique_local_growth
