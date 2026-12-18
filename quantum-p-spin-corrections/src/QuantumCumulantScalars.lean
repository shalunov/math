module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset
namespace FiniteOrderHelper.QuantumLocal

/-- Scalar full-range exponential Taylor bound, not confined to bounded scores. -/
theorem exp_second_any (x : ℝ) :
    |Real.exp x-1-x-x^2/2| ≤ |x|^3*Real.exp |x| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) 3
  simp only [Finset.sum_range_succ,Finset.sum_range_zero, Nat.factorial_zero,
    Nat.factorial_one, Nat.factorial_succ] at h
  have h' : ‖Complex.exp (x:ℂ) -
      ((x:ℂ)^0/((0:ℕ).factorial:ℂ)+(x:ℂ)^1/((1:ℕ).factorial:ℂ)+(x:ℂ)^2/((2:ℕ).factorial:ℂ))‖
      ≤ |x|^3*Real.exp |x| := by simpa using h
  norm_num at h'
  have H : Complex.exp (x:ℂ) - (1+(x:ℂ)+(x:ℂ)^2/2) =
    ((Real.exp x-1-x-x^2/2 : ℝ):ℂ) := by
    push_cast [Complex.ofReal_exp]
    ring
  rw [H,Complex.norm_real,Real.norm_eq_abs] at h'
  exact h'

/-- Scalar first difference used to bound entropy of the identical centered tilt. -/
theorem exp_first_any (x : ℝ) : |Real.exp x-1| ≤ |x| *Real.exp |x| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) 1
  have H : Complex.exp (x:ℂ)-1 = ((Real.exp x-1 : ℝ):ℂ) := by
    push_cast [Complex.ofReal_exp]
    rfl
  rw [Finset.sum_range_one] at h
  norm_num at h
  rw [H,Complex.norm_real,Real.norm_eq_abs] at h
  simpa only [Complex.norm_real,Real.norm_eq_abs] using h

/-- Centering the score makes Z−1 nonnegative. The logarithm then costs
only a quadratic error in Z−1, with no log Taylor theorem. -/
theorem log_increment_close {y : ℝ} (hy : 0 ≤ y) :
    |Real.log (1+y)-y| ≤ y^2/2 := by
  have hpos : 0 < 1+y := by linarith
  have hu := Real.log_le_sub_one_of_pos hpos
  have hl := Real.le_log_one_add_of_nonneg hy
  rw [abs_of_nonpos (by linarith : Real.log (1+y)-y≤0)]
  have hd : 0 < y+2 := by linarith
  have h : y - 2*y/(y+2) = y^2/(y+2) := by field_simp [hd.ne']; ring
  calc
    _ ≤ y - 2*y/(y+2) := by linarith
    _ = _ := h
    _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)

end FiniteOrderHelper.QuantumLocal
#print axioms FiniteOrderHelper.QuantumLocal.exp_second_any
#print axioms FiniteOrderHelper.QuantumLocal.exp_first_any
#print axioms FiniteOrderHelper.QuantumLocal.log_increment_close
