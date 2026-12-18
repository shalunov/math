module

public import Paper3.AverageBound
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

theorem subexp_price (β C : ℝ) (hc : 0 < C) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, price β n * C ≤ Real.exp (n*ε) := by
  let A := (Real.exp 1 + (area β).real Set.univ)*C
  have ha : 0 < A := by unfold A; positivity
  have ht : Tendsto (fun n : ℕ => Real.log A/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [High.polynomial (half_pos he),ht.eventually_le_const (half_pos he),
    eventually_gt_atTop 0] with n hn hl hp
  have hh : A ≤ Real.exp (n*(ε/2)) := by
    rw [← Real.log_le_iff_le_exp ha,mul_comm]
    exact (div_le_iff₀ (by positivity : (0:ℝ)<n)).mp hl
  calc
    _ ≤ A*(n+1:ℝ) := by
      unfold A price
      linarith [mul_nonneg (mul_nonneg (Real.exp_pos 1).le hc.le) (Nat.cast_nonneg n)]
    _ ≤ _ := (mul_le_mul hh hn (by positivity) (Real.exp_pos _).le).trans_eq (by
      rw [← Real.exp_add];congr 1;ring)

theorem hull_ratio (hs : Symmetric μ) (p : ℕ) (hβ : 0 ≤ β) (hr : 0 < r)
    (he : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    price β n * integralZ μ p β (hull (blBall μ code r n)) ≤
      Real.exp (n*ε) * region μ p β r n := by
  have hd : 0 < ε/4 := by positivity
  obtain ⟨C,hc,hu⟩ := hull_upper hs p hβ r hd
  filter_upwards [eventually_gt_atTop 0,region_pos μ p hβ hr,
    (laplace_prob μ p hβ hr).eventually_const_lt (sub_lt_self _ hd),
    subexp_price β C hc (half_pos he)] with n hn hp hl hh
  have hh' : Real.exp (n*(best μ p β r-ε/4)) ≤ region μ p β r n := by
    rw [← Real.le_log_iff_exp_le hp,mul_comm]
    exact ((lt_div_iff₀ (by positivity : (0:ℝ)<n)).mp hl).le
  refine (mul_le_mul_of_nonneg_left (hu n hn) (by unfold price; positivity :
    0 ≤ price β n)).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh' (Real.exp_pos _).le)
  rw [← Real.exp_add,← Real.exp_add]
  exact le_of_eq (by congr 1; ring)
end Paper3.Lap
