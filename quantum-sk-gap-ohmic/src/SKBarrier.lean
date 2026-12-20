module
public import SKDiameter

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {S T : Finset (Fin n)}

open Complex
def stepPole (j : ℕ) : ℝ := (1/2:ℝ)^j

def pole (R a : ℝ) (z : ℂ) := ((a:ℂ)-I*z)⁻¹ - (↑((R^2)⁻¹):ℂ)*((a:ℂ)-I*z)

def barrier (R : ℝ) (m : ℕ) (z : ℂ) := ∑ j ∈ range m, pole R (stepPole j) z

theorem step_pos (j : ℕ) : 0 < stepPole j := by unfold stepPole;positivity

theorem pole_real (R a : ℝ) (z : ℂ) :
    (pole R a z).re = (a+z.im)/((a+z.im)^2+z.re^2) - (R^2)⁻¹*(a+z.im) := by
  simp [pole,inv_re,normSq_apply,sq,sub_neg_eq_add]

theorem barrier_arc {R : ℝ} (hr : 1 < R) (m : ℕ) {z : ℂ} (hi : 0 ≤ z.im)
    (hz : ‖z‖ = R) : (barrier R m z).re ≤ 0 := by
  rw [barrier,re_sum]
  refine sum_nonpos fun j _ => ?_
  have ha := step_pos j
  have e : R^2 ≤ (stepPole j + z.im)^2 + z.re^2 := by
    rw [←hz,Complex.sq_norm,normSq_apply]
    nlinarith [mul_nonneg ha.le hi]
  rw [pole_real,inv_mul_eq_div]
  exact sub_nonpos.mpr (div_le_div_of_nonneg_left (by positivity) (by nlinarith) e)

theorem barrier_cap (R x : ℝ) (m : ℕ) :
    (barrier R m x).re ≤ (2:ℝ)^m - 1 := by
  induction m with
  | zero => simp [barrier]
  | succ m ih =>
    rw [barrier,sum_range_succ,add_re,pole_real,ofReal_im,add_zero,ofReal_re,pow_succ (2:ℝ) m]
    have ha := step_pos m
    have e : stepPole m / (stepPole m ^ 2 + x ^ 2) ≤ 2 ^ m := by
      calc
        _ ≤ stepPole m / stepPole m ^ 2 := div_le_div_of_nonneg_left ha.le
          (by positivity) (le_add_of_nonneg_right (sq_nonneg _))
        _ = (stepPole m)⁻¹ := by field_simp
        _ = 2 ^ m := by simp [stepPole,← inv_pow]
    change (barrier R m x).re + _ ≤ _
    linarith [mul_nonneg (inv_nonneg.mpr (sq_nonneg R)) ha.le]

theorem dyadic_step {a y : ℝ} (ha : 0 < a) (hy : 0 ≤ y) :
    y * (a / (a^2 + y^2)) ≤ 4 * (a/(a+y) - (a/2)/(a/2+y)) := by
  field_simp
  nlinarith [sq_nonneg (a-y)]

theorem barrier_weight (R x : ℝ) (m : ℕ) : |x| * (barrier R m x).re ≤ 4 := by
  suffices |x| * (barrier R m x).re ≤ 4 * (1 - stepPole m/(stepPole m + |x|)) by
    exact this.trans (by have := step_pos m;linarith [show 0 ≤ stepPole m/(stepPole m + |x|) by positivity])
  induction m with
  | zero =>
    simp only [barrier,range_zero,sum_empty,zero_re,mul_zero,stepPole,pow_zero]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr ((div_le_one (by positivity)).mpr
      (le_add_of_nonneg_right (abs_nonneg _))))
  | succ m ih =>
    have ha := step_pos m
    have he := dyadic_step ha (abs_nonneg x)
    rw [sq_abs] at he
    rw [barrier,sum_range_succ,add_re,pole_real,ofReal_im,add_zero,ofReal_re,
      show stepPole (m+1) = stepPole m/2 by unfold stepPole;rw [pow_succ];ring]
    change |x| * ((barrier R m x).re + _) ≤ _
    linarith [mul_nonneg (abs_nonneg x) (mul_nonneg (inv_nonneg.mpr (sq_nonneg R)) ha.le)]

-- REPORTS
end SK
end
end
#check SK.step_pos
#print axioms SK.step_pos
#check SK.pole_real
#print axioms SK.pole_real
#check SK.barrier_arc
#print axioms SK.barrier_arc
#check SK.barrier_cap
#print axioms SK.barrier_cap
#check SK.dyadic_step
#print axioms SK.dyadic_step
#check SK.barrier_weight
#print axioms SK.barrier_weight
