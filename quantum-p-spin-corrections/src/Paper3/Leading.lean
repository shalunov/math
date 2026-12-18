module

public import Paper3.FiniteTypical
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.Cut
variable {p n : ℕ} {t : ℝ}
open scoped Classical
local notation "d" => High.dist
variable {β Γ : ℝ} {k : ℕ} {D : ℝ}

theorem Valid.upper (h : Valid t k D p) (hβ : 0 < β) (hΓ : 0 ≤ Γ) :
    Paper3.upper β Γ p ≤ max (rem β) (β*t+free β Γ)+limitLoss β Γ k D p := by
  apply le_of_forall_pos_le_add
  intro u hu
  have he : 0 < u/3 := by positivity
  apply limsup_le_of_le (Thermo.pressure_bounds p hβ.le hΓ).2.isCoboundedUnder_le
  filter_upwards [eventually_gt_atTop 0,h.typical hβ hΓ he,
    (h.loss_limit β Γ).eventually_le_const (show limitLoss β Γ k D p < limitLoss β Γ k D p+u/3
      by linarith)] with n hn hg hl
  obtain ⟨g,hw,hc,hf⟩ := hg
  have ht := log_cut hn hβ.le hΓ 0 hw
  rw [value_zero] at ht
  have hh := ht.trans (add_le_add (near_ceiling hc he.le β Γ t 0) hl)
  simp only [ceiling,mul_zero,add_zero] at hh
  linarith

theorem loss_zero (β Γ : ℝ) (k : ℕ) (D : ℝ) :
    Tendsto (limitLoss β Γ k D) atTop (𝓝 0) := by
  have hh : Tendsto (fun p : ℕ => k*D/(p:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  unfold limitLoss
  simpa only [Real.sqrt_zero,mul_zero] using hh.sqrt.const_mul (2*β*Γ)

theorem leading_upper (hβ : 0 < β) (hΓ : 0 ≤ Γ) {b : ℝ} (hb : max (rem β) (free β Γ) < b) :
    ∀ᶠ p : ℕ in atTop, upper β Γ p < b := by
  let u := (b-free β Γ)/2/β
  have hh := (max_lt_iff.mp hb)
  have hu : 0 < u := div_pos (half_pos (sub_pos.mpr hh.2)) hβ
  obtain ⟨k,D,_,hv⟩ := parameters hu
  have he : 0 < b-max (rem β) (β*u+free β Γ) := by
    apply sub_pos.mpr
    refine max_lt hh.1 ?_
    rw [show β*u=(b-free β Γ)/2 by unfold u; field_simp]
    linarith [hh.2]
  filter_upwards [hv,(loss_zero β Γ k D).eventually_lt_const he] with p hp hl
  exact (hp.upper hβ hΓ).trans_lt (by linarith)

theorem leading_lower (hβ : 0 < β) (hΓ : 0 ≤ Γ) {b : ℝ} (hb : b < max (rem β) (free β Γ)) :
    ∀ᶠ p : ℕ in atTop, b < lower β Γ p := by
  rcases lt_max_iff.mp hb with he|he
  · filter_upwards [(High.static_limits hβ).1.eventually_const_lt he] with p hp
    exact hp.trans_le (liminf_le_liminf
      (Eventually.of_forall fun n => pressure_static_lower n p hβ.le hΓ)
      (Thermo.pressure_bounds p hβ.le le_rfl).2 (Thermo.pressure_bounds p hβ.le hΓ).1.isCoboundedUnder_ge)
  exact Eventually.of_forall fun p => he.trans_le (Thermo.free_lower p hβ.le hΓ)

theorem ordered (p : ℕ) (hβ : 0 < β) (hΓ : 0 ≤ Γ) : lower β Γ p ≤ upper β Γ p :=
  liminf_le_limsup (Thermo.pressure_bounds p hβ.le hΓ).1 (Thermo.pressure_bounds p hβ.le hΓ).2

theorem leading (hβ : 0 < β) (hΓ : 0 ≤ Γ) :
    Tendsto (lower β Γ) atTop (𝓝 (max (rem β) (free β Γ))) ∧
    Tendsto (upper β Γ) atTop (𝓝 (max (rem β) (free β Γ))) := by
  constructor
  · exact tendsto_order.mpr ⟨fun _ hb => leading_lower hβ hΓ hb,
      fun _ hb => (leading_upper hβ hΓ hb).mono fun p hp => (ordered p hβ hΓ).trans_lt hp⟩
  exact tendsto_order.mpr ⟨fun _ hb => (leading_lower hβ hΓ hb).mono
    fun p hp => hp.trans_le (ordered p hβ hΓ),fun _ hb => leading_upper hβ hΓ hb⟩

theorem physical (hβ : 0 < β) (hΓ : 0 ≤ Γ) :
    Tendsto (fun p => liminf (fun n => Distinct.pressure n p β Γ) atTop)
      atTop (𝓝 (max (rem β) (free β Γ))) ∧
    Tendsto (fun p => limsup (fun n => Distinct.pressure n p β Γ) atTop)
      atTop (𝓝 (max (rem β) (free β Γ))) := by
  simp_rw [(Distinct.envelopes _ hβ.le hΓ).1,(Distinct.envelopes _ hβ.le hΓ).2]
  exact leading hβ hΓ

theorem envelope (hβ : 0 < β) (hΓ : 0 ≤ Γ) {Φ : ℕ → ℝ}
    (h : ∀ p, Φ p = lower β Γ p ∨ Φ p = upper β Γ p) :
    Tendsto Φ atTop (𝓝 (max (rem β) (free β Γ))) := by
  obtain ⟨hl,hu⟩ := leading hβ hΓ
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
  · intro p; rcases h p with e|e <;> rw [e]
    exact ordered p hβ hΓ
  intro p; rcases h p with e|e <;> rw [e]
  exact ordered p hβ hΓ

theorem strict (hβ : 0 < β) (hΓ : 0 ≤ Γ) {Φ : ℕ → ℝ}
    (h : ∀ p, Φ p = lower β Γ p ∨ Φ p = upper β Γ p) :
    (free β Γ > rem β → Tendsto Φ atTop (𝓝 (free β Γ))) ∧
    (free β Γ < rem β → β < 2*a → Tendsto Φ atTop (𝓝 (β^2/4))) ∧
    (free β Γ < rem β → β > 2*a → Tendsto Φ atTop (𝓝 (β*a-Real.log 2))) := by
  have hh := envelope hβ hΓ h
  refine ⟨fun he => ?_,fun he hb => ?_,fun he hb => ?_⟩
  · rwa [max_eq_right he.le] at hh
  · rwa [max_eq_left he.le,rem,if_pos hb.le] at hh
  rwa [max_eq_left he.le,rem,if_neg (not_le.mpr hb)] at hh
end Paper3.Cut
