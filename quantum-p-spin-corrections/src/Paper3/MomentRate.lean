module

public import Paper3.VertexSecond
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.High
variable {p n : ℕ} {r x t : ℝ}
variable {d : ℝ}
def momentRatio (n p : ℕ) (t : ℝ) := second n p t / (mean n p t)^2

theorem Guard.ratio_upper (hg : Guard p t d) (ht : 0 ≤ t) {u : ℝ} (hu : 0 < u) :
    ∀ᶠ n : ℕ in atTop, momentRatio n p t ≤ Real.exp (n*(d+u)) := by
  filter_upwards [mean_lower p ht (show 0 < u/4 by positivity),
    polynomial (show 0 < u/2 by positivity),eventually_gt_atTop 0] with n hl hb hn
  have hm := (Real.exp_pos _).trans_le hl
  unfold momentRatio
  rw [div_le_iff₀ (by positivity)]
  refine (hg.bound hn ht).trans ((mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le).trans ?_)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.exp_pos _).le hl 2) (Real.exp_pos _).le)
  rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]
  congr 1
  push_cast
  ring

theorem ratio_lower (p : ℕ) (ht : 0 ≤ t) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ momentRatio n p t := by
  filter_upwards [mean_lower p ht zero_lt_one] with n hl
  have hm := (Real.exp_pos _).trans_le hl
  exact (one_le_div (by positivity : 0 < (mean n p t)^2)).mpr (jensen n p t)

theorem Guard.ratio_rate (hg : Guard p t 0) (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => Real.log (momentRatio n p t)/n) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [ratio_lower p ht] with n h
    exact hb.trans_le (div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg n))
  intro b hb
  filter_upwards [hg.ratio_upper ht (half_pos hb),ratio_lower p ht,eventually_gt_atTop 0]
    with n hu hl hn
  have hh := Real.log_le_log (zero_lt_one.trans_le hl) hu
  rw [Real.log_exp,zero_add] at hh
  exact lt_of_le_of_lt ((div_le_iff₀ (by positivity : (0:ℝ)<n)).mpr (by linarith)) (half_lt_self hb)

theorem Guard.ratio_limsup (hg : Guard p t d) (ht : 0 ≤ t) :
    limsup (fun n : ℕ => Real.log (momentRatio n p t)/n) atTop ≤ d := by
  have hc : IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ => Real.log (momentRatio n p t)/n) := by
    refine ⟨0,?_⟩
    change ∀ᶠ n : ℕ in atTop, 0 ≤ Real.log (momentRatio n p t)/n
    filter_upwards [ratio_lower p ht] with n h
    exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg n)
  apply le_of_forall_pos_le_add
  intro u hu
  apply limsup_le_of_le hc.isCoboundedUnder_le
  filter_upwards [hg.ratio_upper ht hu,ratio_lower p ht,eventually_gt_atTop 0] with n H hl hn
  have hh := Real.log_le_log (zero_lt_one.trans_le hl) H
  rw [Real.log_exp] at hh
  exact (div_le_iff₀ (by positivity : (0:ℝ)<n)).mpr (by linarith)
end Paper3.High
