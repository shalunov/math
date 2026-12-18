module

public import FrozenFeatureAlmost
public import Paper3.QuenchedCost

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Set
open scoped ENNReal Classical Topology

namespace Paper3.FrozenUpper

def omitted (n p : ℕ) (β b : ℝ) : Set (Paths n) :=
  Cut.mobile n b ∪ {w | ‖meanFeature p β w‖^2 < 1-b}

theorem omitted_meas (n p : ℕ) (β b : ℝ) : MeasurableSet (omitted n p β b) :=
  (Cut.mobile_meas n b).union (measurableSet_lt ((meanFeature_meas p β).norm.pow_const _) measurable_const)

theorem floor_radius_limit {d : ℝ} (hd : 0≤d) :
    Tendsto (fun n : ℕ => ((⌊(n:ℝ)*d⌋₊ : ℕ):ℝ)/n) atTop (𝓝 d) := by
  have hz : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => d-1/(n:ℝ)) atTop (𝓝 d) := by
    simpa using hz.const_sub d
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ)<n := by exact_mod_cast hn
    rw [le_div_iff₀ hn']
    have h := Nat.lt_floor_add_one ((n:ℝ)*d)
    have he : (d-1/(n:ℝ))*n = n*d-1 := by field_simp [hn'.ne']
    rw [he]
    linarith
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ)<n := by exact_mod_cast hn
    exact (div_le_iff₀ hn').mpr (by simpa [mul_comm] using
      (Nat.floor_le (show 0≤(n:ℝ)*d by positivity)))

theorem floor_radius_small {d : ℝ} (hd : 0≤d) (hd' : d<1/2) (n : ℕ) :
    2*⌊(n:ℝ)*d⌋₊≤n := by
  have h := Nat.floor_le (show 0≤(n:ℝ)*d by positivity)
  have h' := mul_le_mul_of_nonneg_left hd'.le (Nat.cast_nonneg n : (0:ℝ)≤n)
  exact_mod_cast (show (2:ℝ)*⌊(n:ℝ)*d⌋₊≤n by linarith)

theorem omitted_fixed {β Γ b : ℝ} (hβ : 2*a<β) (hΓ : 0≤Γ)
    (hstrict : free β Γ<rem β) (hb : 0<b) :
    ∀ᶠ p : ℕ in atTop, Cut.Kept β Γ p (fun n => omitted n p β b) := by
  have hβ₀ : 0<β := by linarith [a_pos]
  let s := 1-min (b/4) (1/4)
  have hz₁ : 0 < min (b/4) (1/4) := lt_min (by positivity) (by norm_num)
  have hz₂ : min (b/4) (1/4) ≤ 1/4 := min_le_right .. 
  have hs : 0<s := by unfold s; linarith
  have hs' : s<1 := by unfold s; linarith
  have hsnear : 1-b ≤ s^2 := by
    have hh := min_le_left (b/4) (1/4)
    unfold s
    nlinarith [sq_nonneg (min (b/4) (1/4 : ℝ))]
  let A := a+1
  have hA : a<A := by unfold A; linarith
  obtain ⟨θ,k,u,d,hθ,hθ',hk,hu,hd,hd',hgap⟩ :=
    strict_defect_parameters (Γ:=Γ) (A:=A) hβ hs hs'
  let rate := defectRate β Γ s A u d θ k
  let c₀ := (rem β-rate)/4
  have hc₀ : 0<c₀ := by unfold c₀ rate; linarith
  have hceiling : rate+3*c₀ < rem β := by unfold c₀; linarith
  let b₀ := min b d
  have hb₀ : 0<b₀ := lt_min hb hd
  obtain ⟨s₁,hs₁,htilt⟩ := Cut.classical_margin hstrict
  let c := min (s₁*b₀) c₀ /2
  have hc : 0<c := half_pos (lt_min (mul_pos hs₁ hb₀) hc₀)
  let R (n : ℕ) := ⌊(n:ℝ)*d⌋₊
  filter_upwards [Cut.classical_activity hβ₀ hΓ hs₁ hstrict htilt hb₀,
    Cut.leading_lower hβ₀ hΓ (lt_max_of_lt_left hceiling)] with p ha hl
  refine ⟨c,hc,?_⟩
  intro Ω _ μ _ g hg
  have hdef :=
    sampled_defective_ae hk g hg hβ₀ hΓ hA hs.le hu.le hθ hθ' hc₀ R
      (Eventually.of_forall (floor_radius_small hd.le hd')) (floor_radius_limit hd.le)
  filter_upwards [ha hg,hdef,quenched_centering hβ₀ hΓ hg] with ω ha' hdef' hcenter
  have hmass : ∀ᶠ n : ℕ in atTop,
      Cut.mass β Γ (g n ω) (omitted n p β b) ≤ Real.exp (-(n*c)) := by
    filter_upwards [eventually_gt_atTop 0,ha',hdef',
      hcenter.eventually_const_le (show -c₀<0 by linarith),
      eventually_lt_of_lt_liminf hl (Thermo.pressure_bounds p hβ₀.le hΓ).2,
      Cut.combine (mul_pos hs₁ hb₀) hc₀] with n hn hact hdefn hcent hlo hcomb
    have hn' : (0:ℝ)<n := by exact_mod_cast hn
    have hsample : rate+2*c₀ ≤ Cut.sample β Γ (g n ω) := by unfold Cut.sample; linarith
    have hsubset : omitted n p β b ∩ (Cut.mobile n b₀)ᶜ ⊆ defective p β (R n) s := by
      intro w hw
      have hactn : (Cut.active w : ℝ)<n*b₀ := lt_of_not_ge hw.2
      have hR : Cut.active w ≤ R n := by
        apply Nat.le_floor
        exact hactn.le.trans (mul_le_mul_of_nonneg_left (min_le_right b d) hn'.le)
      have hnorm : ‖meanFeature p β w‖^2 < 1-b := by
        rcases hw.1 with h|h
        · exfalso
          exact (not_le.mpr hactn) ((mul_le_mul_of_nonneg_left (min_le_left b d) hn'.le).trans h)
        · exact h
      exact ⟨hR,(sq_le_sq₀ (norm_nonneg _) hs.le).mp (hnorm.le.trans hsnear)⟩
    have hsplit : Cut.mass β Γ (g n ω) (omitted n p β b) ≤
        Cut.mass β Γ (g n ω) (Cut.mobile n b₀) + Cut.mass β Γ (g n ω) (defective p β (R n) s) := by
      unfold Cut.mass
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ (Z_pos _ _ _).le
      refine (Cut.split_piece _ hβ₀.le hΓ (omitted_meas n p β b) (Cut.mobile_meas n b₀)).trans ?_
      apply add_le_add le_rfl
      unfold Cut.piece
      apply setIntegral_mono_set (reward_integrable _ hβ₀.le hΓ).integrableOn
        (ae_of_all _ (fun _ => (Real.exp_pos _).le))
      exact ae_of_all _ hsubset
    have hr : Cut.mass β Γ (g n ω) (defective p β (R n) s) ≤ Real.exp (-(n*c₀)) := by
      unfold Cut.mass
      refine (div_le_div_of_nonneg_right hdefn.le (Z_pos _ _ _).le).trans ?_
      apply (div_le_iff₀ (Z_pos _ _ _)).mpr
      rw [← Real.exp_log (Z_pos β Γ (g n ω)),← Real.exp_add,Real.exp_le_exp]
      have hlog : (n:ℝ)*(rate+2*c₀) ≤ Real.log (Z β Γ (g n ω)) := by
        simpa only [mul_comm] using (le_div_iff₀ hn').mp hsample
      linarith
    exact hsplit.trans ((add_le_add hact hr).trans hcomb)
  obtain ⟨hpos,hlim⟩ := Cut.preserve hβ₀.le hΓ hc (omitted_meas · p β b) hmass
  exact ⟨hmass.and hpos,hlim⟩

theorem physical_feature_localization {β Γ : ℝ} (hβ : 2*a<β) (hΓ : 0≤Γ)
    (hstrict : free β Γ<rem β) :
    ∃ b, Cut.Shrinks b ∧ ∀ᶠ p : ℕ in atTop,
      Cut.SamePressure β Γ p (fun n => (omitted n p β (b p))ᶜ) := by
  have hβ₀ : 0<β := by linarith [a_pos]
  obtain ⟨b,hb,hp⟩ := Cut.diagonal
    (P:=fun p b => Cut.Kept β Γ p (fun n => omitted n p β b))
    (fun _ hb => omitted_fixed hβ hΓ hstrict hb)
  refine ⟨b,hb,?_⟩
  filter_upwards [hp] with p hp
  apply Cut.Kept.expected hβ₀ hΓ
  simpa only [compl_compl] using hp

end Paper3.FrozenUpper
#print axioms Paper3.FrozenUpper.physical_feature_localization
