module
public import SKBarrier

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {S T : Finset (Fin n)}

open Complex
theorem barrier_diff (R : ℝ) (m : ℕ) {z : ℂ} (hi : 0 ≤ z.im) :
    DifferentiableAt ℂ (barrier R m) z := by
  unfold barrier
  apply DifferentiableAt.fun_sum
  intro j _
  have hn : (stepPole j:ℂ)-I*z ≠ 0 := by
    intro h
    have e := congrArg re h
    simp at e
    linarith [step_pos j]
  unfold pole
  have q : DifferentiableAt ℂ (fun w => (stepPole j:ℂ)-I*w) z := by fun_prop
  exact (q.inv hn).sub (q.const_mul _)

theorem barrier_lower {R : ℝ} (hr : 1 < R) (m : ℕ) :
    (m:ℝ)*(1-(R^2)⁻¹) - 4*(1-stepPole m) ≤ (barrier R m I).re := by
  have hp : (R^2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
  induction m with
  | zero => simp [barrier,stepPole]
  | succ m ih =>
    rw [barrier,sum_range_succ,add_re,pole_real,I_im,I_re,Nat.cast_succ,
      show stepPole (m+1) = stepPole m/2 by unfold stepPole;rw [pow_succ];ring]
    have ha := step_pos m
    have h : 1 - stepPole m ≤ (stepPole m+1)/((stepPole m+1)^2 + 0^2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sq_nonneg (stepPole m)) (by positivity : 0 ≤ stepPole m+1)]
    change _ ≤ (barrier R m I).re + _
    linarith [mul_le_mul_of_nonneg_right hp.le ha.le]

theorem barrier_diverges {R : ℝ} (hr : 1 < R) :
    Tendsto (fun m => (barrier R m I).re) atTop atTop := by
  have hp : (R^2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
  refine tendsto_atTop_mono (fun m => ?_) (tendsto_atTop_add_const_right atTop (-4:ℝ)
    (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr hp)))
  linarith [barrier_lower hr m,step_pos m]

def multB (c R : ℝ) (m : ℕ) (z : ℂ) := Complex.exp ((c:ℂ)*barrier R m z)

theorem mult_norm (c R : ℝ) (m : ℕ) (z : ℂ) :
    ‖multB c R m z‖ = Real.exp (c*(barrier R m z).re) := by
  simp [multB,norm_exp]

theorem mult_diff (c R : ℝ) (m : ℕ) {z : ℂ} (hi : 0 ≤ z.im) :
    DifferentiableAt ℂ (multB c R m) z :=
  ((barrier_diff R m hi).const_mul (c:ℂ)).cexp

-- REPORTS
end SK
end
end
#check SK.barrier_diff
#print axioms SK.barrier_diff
#check SK.barrier_lower
#print axioms SK.barrier_lower
#check SK.barrier_diverges
#print axioms SK.barrier_diverges
#check SK.mult_norm
#print axioms SK.mult_norm
#check SK.mult_diff
#print axioms SK.mult_diff
