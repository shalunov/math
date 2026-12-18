module

public import Paper3.LocalizedUpper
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
def crossQ (w v : Paths n) (z : Time) :=
  (∑ i, pm (Paper3.value (w i) z.1)*pm (Paper3.value (v i) z.2))/(n:ℝ)

theorem pm_unit (b : Bool) : |pm b| = 1 := by cases b <;> norm_num [pm]

theorem cross_abs (w v : Paths n) (z : Time) : |crossQ w v z| ≤ 1 := by
  unfold crossQ
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  rcases Nat.eq_zero_or_pos n with hn|hn
  · simp [hn]
  rw [div_le_iff₀ (by positivity : (0:ℝ)<n)]
  exact (abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_mul,pm_unit])

theorem cross_power (w v : Paths n) (p : ℕ) : B (fun z => crossQ w v z ^ p) := by
  have hp := measurable_of_countable pm
  have hm : Measurable (crossQ w v) :=
    (Finset.measurable_sum univ fun _ _ =>
      (hp.comp (measurable_value.comp (measurable_const.prodMk measurable_fst))).mul
      (hp.comp (measurable_value.comp (measurable_const.prodMk measurable_snd)))).div_const _
  apply B.of_bound (hm.pow_const p) (c:=1)
  intro z
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (cross_abs w v z)

theorem cross_integral (w v : Paths n) (p : ℕ) (β : ℝ) :
    actionCov p β w v = (n:ℝ)/2 * ∫ z, crossQ w v z ^ p ∂area β := by
  have he : (∫ z, crossQ w v z ^ p ∂area β) =
      ∑ x, occupation β w x * ∑ y, occupation β v y * overlap x y ^ p := by
    rw [integral_prod _ ((cross_power w v p).int _)]
    rw [visit_sum β w (fun x => ∑ y, occupation β v y * overlap x y ^ p)]
    apply integral_congr_ae
    filter_upwards with t
    rw [visit_sum β v (fun y => overlap (state w t) y ^ p)]
    rfl
  rw [he,cov_overlap]
  simp only [mul_sum,mul_assoc]

def jointWeight (p : ℕ) (β : ℝ) (z : Paths n × Paths n) :=
  weight p β z.1 * weight p β z.2 * Real.exp (actionCov p β z.1 z.2)

theorem joint_expect (p : ℕ) (β : ℝ) (z : Paths n × Paths n) :
    (∫ g, Real.exp (action β g z.1) * Real.exp (action β g z.2) ∂disorder n p) =
      jointWeight p β z := by
  have he := replica_mgf p β 1 1 z.1 z.2
  simp only [one_mul] at he
  simp only [jointWeight,weight,← Real.exp_add,he]
  congr 1
  ring

theorem joint_upper (p : ℕ) (hβ : 0 ≤ β) (z : Paths n × Paths n) :
    jointWeight p β z ≤ Real.exp (n*β^2) := by
  have hh : 2*actionCov p β z.1 z.2 ≤ actionCov p β z.1 z.1+actionCov p β z.2 z.2 := by
    simp only [actionCov,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun i _ => by
      nlinarith [sq_nonneg (feature p β z.1 i - feature p β z.2 i)]
  rw [jointWeight,weight,weight,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith [(cov_bounds p hβ z.1).2,(cov_bounds p hβ z.2).2]
end Paper3.Lap
