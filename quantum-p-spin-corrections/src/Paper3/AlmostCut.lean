module

public import Paper3.LogCut
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.Cut
variable {p n : ℕ} {t : ℝ}
open scoped Classical
local notation "d" => High.dist
variable {β Γ s u : ℝ} {k : ℕ} {D : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {g : (n : ℕ) → Ω → Couplings n p}

theorem near_ceiling {x b : ℝ} (hx : x ≤ b+u) (hu : 0 ≤ u) (β Γ t s : ℝ) :
    ceiling β Γ t s x ≤ ceiling β Γ t s b + u := by
  unfold ceiling
  apply max_le
  · exact le_trans (by linarith : x + β*s ≤ b+β*s+u) (add_le_add_left (le_max_left _ _) _)
  exact (le_max_right _ _).trans (le_add_of_nonneg_right hu)

theorem static_ae (hβ : 0 < β) (hg : ∀ n, MeasurePreserving (g n) μ (disorder n p)) :
    ∀ᵐ z ∂μ, ∀ u : ℝ, 0 < u → ∀ᶠ n : ℕ in atTop, sample β 0 (g n z) ≤ rem β+u := by
  filter_upwards [quenched_centering hβ le_rfl hg] with z hz
  intro u hu
  filter_upwards [eventually_gt_atTop 0,hz.eventually_le_const hu] with n hn h
  unfold sample
  linarith [pressure_static_upper hn p hβ]

theorem free_ae (hβ : 0 < β) (hΓ : 0 ≤ Γ) (hg : ∀ n, MeasurePreserving (g n) μ (disorder n p)) :
    ∀ᵐ z ∂μ, ∀ u : ℝ, 0 < u → ∀ᶠ n : ℕ in atTop, free β Γ-u ≤ sample β Γ (g n z) := by
  filter_upwards [quenched_centering hβ hΓ hg] with z hz
  intro u hu
  filter_upwards [eventually_gt_atTop 0,hz.eventually_const_le (neg_neg_of_pos hu)] with n hn h
  unfold sample free
  linarith [pressure_free_lower hn p hβ.le hΓ]

theorem Valid.estimate (h : Valid t k D p) (hβ : 0 < β) (hΓ : 0 ≤ Γ)
    (hg : ∀ n, MeasurePreserving (g n) μ (disorder n p)) :
    ∀ᵐ z ∂μ, ∀ s : ℝ, ∀ u : ℝ, 0 < u → ∀ᶠ n : ℕ in atTop,
      value β Γ t s (g n z) ≤ ceiling β Γ t s (rem β)+limitLoss β Γ k D p+u := by
  filter_upwards [static_ae hβ hg,h.ae hg] with z hz hs
  intro s u hu
  filter_upwards [eventually_gt_atTop 0,hz (u/2) (half_pos hu),hs,
    (h.loss_limit β Γ).eventually_le_const
      (show limitLoss β Γ k D p < limitLoss β Γ k D p + u/2 by linarith)] with n hn h₁ h₂ h₃
  exact (log_cut hn hβ.le hΓ s h₂).trans
    ((add_le_add (near_ceiling h₁ (half_pos hu).le β Γ t s) h₃).trans_eq (by ring))

theorem Valid.cut (h : Valid t k D p) (hβ : 0 < β) (hΓ : 0 ≤ Γ)
    (hg : ∀ n, MeasurePreserving (g n) μ (disorder n p)) :
    ∀ᵐ z ∂μ, ∀ s : ℝ, 0 ≤ s →
      limsup (fun n => value β Γ t s (g n z)) atTop ≤
        max (rem β+β*s) (free β Γ+β*t)+2*β*Γ*Real.sqrt (k*D)/Real.sqrt p := by
  filter_upwards [h.estimate hβ hΓ hg,free_ae hβ hΓ hg] with z hz hf
  intro s hs
  have hb : IsBoundedUnder (· ≥ ·) atTop (fun n => value β Γ t s (g n z)) := by
    refine ⟨free β Γ-1,?_⟩
    change ∀ᶠ n : ℕ in atTop, free β Γ-1 ≤ value β Γ t s (g n z)
    filter_upwards [hf 1 zero_lt_one] with n hn
    exact hn.trans (div_le_div_of_nonneg_right
      (Real.log_le_log (Z_pos _ _ _) (reward_mono hβ.le hs Γ t _)) (Nat.cast_nonneg _))
  rw [add_comm (free β Γ) (β*t),← loss_formula _ _ _ h.scale]
  apply le_of_forall_pos_le_add
  exact fun u hu => limsup_le_of_le hb.isCoboundedUnder_le (hz s u hu)
end Paper3.Cut
