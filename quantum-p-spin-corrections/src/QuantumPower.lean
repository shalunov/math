module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Nat.Init
@[expose] public section

namespace FiniteOrderHelper.QuantumLocal

/-- Degree-exact first difference on a symmetric interval, including odd powers. -/
lemma power_first {x y a : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ a) (n : ℕ) :
    |x^(n+1)-y^(n+1)| ≤ ((n:ℝ)+1)*a^n*|x-y| := by
  have ha := (abs_nonneg x).trans hx
  induction n with
  | zero => simp
  | succ n ih =>
    have he : x^(n+1+1)-y^(n+1+1) =
        x*(x^(n+1)-y^(n+1))+y^(n+1)*(x-y) := by
      rw [pow_succ x (n+1),pow_succ y (n+1)]; ring
    rw [he]
    calc
      _ ≤ |x*(x^(n+1)-y^(n+1))|+|y^(n+1)*(x-y)| := abs_add_le ..
      _ ≤ a*(((n:ℝ)+1)*a^n*|x-y|)+a^(n+1)*|x-y| := by
        rw [abs_mul,abs_mul,abs_pow]
        exact add_le_add (mul_le_mul hx ih (abs_nonneg _) ha)
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hy _) (abs_nonneg _))
      _ = _ := by rw [pow_succ a n,Nat.cast_succ]; ring

/-- Degree-exact second-order remainder: no parity or differentiability exceptions. -/
lemma power_second {x y a : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ a) (n : ℕ) :
    |x^(n+2)-y^(n+2)-((n:ℝ)+2)*y^(n+1)*(x-y)| ≤
      (((n:ℝ)+2)*((n:ℝ)+1)/2)*a^n*(x-y)^2 := by
  have ha := (abs_nonneg x).trans hx
  induction n with
  | zero =>
    have he : x ^ (0+2)-y^(0+2)-((0:ℝ)+2)*y^(0+1)*(x-y)=(x-y)^2 := by
      norm_num; ring
    norm_num at he ⊢
    rw [he,abs_of_nonneg (sq_nonneg _)]
  | succ n ih =>
    have he : x^(n+1+2)-y^(n+1+2)-((n:ℝ)+1+2)*y^(n+1+1)*(x-y) =
        x*(x^(n+2)-y^(n+2)-((n:ℝ)+2)*y^(n+1)*(x-y)) +
        ((n:ℝ)+2)*y^(n+1)*(x-y)^2 := by
      rw [show n+1+2=n+2+1 by omega,pow_succ x (n+2),pow_succ y (n+2),
        pow_succ y (n+1)]
      ring
    rw [Nat.cast_succ,he]
    calc
      _ ≤ |x*(x^(n+2)-y^(n+2)-((n:ℝ)+2)*y^(n+1)*(x-y))| +
          |((n:ℝ)+2)*y^(n+1)*(x-y)^2| := abs_add_le ..
      _ ≤ a*((((n:ℝ)+2)*((n:ℝ)+1)/2)*a^n*(x-y)^2) +
          ((n:ℝ)+2)*a^(n+1)*(x-y)^2 := by
        have hn : 0 ≤ (n:ℝ)+2 := by positivity
        have hs : |(x-y)^2| = (x-y)^2 := abs_of_nonneg (sq_nonneg _)
        simp only [abs_mul, hs, abs_of_nonneg hn, abs_pow]
        exact add_le_add (mul_le_mul hx ih (abs_nonneg _) ha)
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hy _) hn) (sq_nonneg _))
      _ = _ := by rw [pow_succ a n]; ring

end FiniteOrderHelper.QuantumLocal
#print axioms FiniteOrderHelper.QuantumLocal.power_second
