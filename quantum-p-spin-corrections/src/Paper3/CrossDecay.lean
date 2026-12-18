module

public import Paper3.ProfileDecay
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace Paper3.Lap
open Cut Thermo
attribute [local instance] PiCountable.metricSpace
variable {n p : ℕ} {β Γ : ℝ}
open Interp
variable {μ ν : Measure Loop} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {h f : Loop → ℝ} {δ ε r : ℝ}

theorem cross_even (hn : 0 < n) (w v : Paths n) (β : ℝ) {k : ℕ} (hk : Even k) :
    2 * (∫ z, |crossQ w v z| ^ k ∂area β) ≤
      (∫ z, |q w z| ^ k ∂area β) + (∫ z, |q v z| ^ k ∂area β) := by
  have he : 2*actionCov k β w v ≤ actionCov k β w w+actionCov k β v v := by
    simp only [actionCov,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun i _ => by
      nlinarith [sq_nonneg (feature k β w i - feature k β v i)]
  have hw := cov_integral w k β
  have hv := cov_integral v k β
  rw [cross_integral w v k β] at he
  simp only [hk.pow_abs]
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<n by positivity)
  linarith

theorem cross_int (β : ℝ) (k : ℕ) (w v : Paths n) :
    Integrable (fun z => |crossQ w v z| ^ k) (area β) := by
  simp only [← abs_pow]
  exact ((cross_power w v k).int _).abs

theorem uniform_cross (hβ : 0 < β) (hΓ : 0 < Γ) {b : ℕ → ℝ}
    (hb : Shrinks b) (he : 0 < ε) :
    ∀ᶠ p in atTop, ∀ n : ℕ, 0 < n → ∀ w ∈ blBall (bare β Γ) code (b p) n,
    ∀ v ∈ blBall (bare β Γ) code (b p) n,
      (∫ z, |crossQ w v z| ^ (p-2) ∂area β) < ε := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp (uniform_self hβ hΓ hb.2.1 he)
  filter_upwards [eventually_ge_atTop (2*K+2)] with p hp
  intro n hn w hw v hv
  have ht (u : Paths n) (hu : u ∈ blBall (bare β Γ) code (b p) n) :
      (∫ z, |q u z| ^ (2*K) ∂area β) < ε := by
    apply hK (2*K) (by omega) _ hn
    obtain ⟨r,hr,hh⟩ := hu
    exact ⟨r,hr.trans_le (hb.1 (by omega)),hh⟩
  refine lt_of_le_of_lt (integral_mono (cross_int β (p-2) w v) (cross_int β (2*K) w v)
    (fun z => pow_le_pow_of_le_one (abs_nonneg _) (cross_abs w v z) (by omega))) ?_
  linarith [cross_even hn w v β (show Even (2*K) from even_two_mul _),ht w hw,ht v hv]
end Paper3.Lap
