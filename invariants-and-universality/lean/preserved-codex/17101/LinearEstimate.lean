import HostCategory
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace IU17101

/-- For a representation in the closed unit ball, the norm distance on its
image is bi-invariant. The error in linearizing a power at the identity is
at most quadratic in the corresponding multiple of the displacement. -/
theorem linear_estimate {Q : MG} {E : Type} [NormedRing E] [NormedAlgebra ℝ E]
    (π : Q →* E) (hb : ∀ z, ‖π z‖ ≤ 1) :
    (∀ a x y : Q, ‖π (a * x) - π (a * y)‖ = ‖π x - π y‖) ∧
    (∀ a x y : Q, ‖π (x * a) - π (y * a)‖ = ‖π x - π y‖) ∧
    (∀ (z : Q) (k : ℕ), ‖(π (z ^ k) - 1) - (k : ℝ) • (π z - 1)‖ ≤
      ((k : ℝ) * ‖π z - 1‖) ^ 2) := by
  have hl (a x y : Q) : ‖π (a * x) - π (a * y)‖ ≤ ‖π x - π y‖ := by
    rw [map_mul, map_mul, ← mul_sub]
    exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hb a))
  have hr (a x y : Q) : ‖π (x * a) - π (y * a)‖ ≤ ‖π x - π y‖ := by
    rw [map_mul, map_mul, ← sub_mul]
    exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hb a))
  refine ⟨fun a x y => le_antisymm (hl a x y) ?_,
    fun a x y => le_antisymm (hr a x y) ?_, ?_⟩
  · simpa only [inv_mul_cancel_left] using hl a⁻¹ (a * x) (a * y)
  · simpa only [mul_inv_cancel_right] using hr a⁻¹ (x * a) (y * a)
  intro z k
  induction k with
  | zero => simp
  | succ k ih =>
    -- Multiply the preceding remainder by π z. The new term contains two
    -- factors of π z - 1, and needs no commutation in the normed algebra.
    have step : (π (z ^ (k + 1)) - 1) - ((k + 1 : ℕ) : ℝ) • (π z - 1) =
        ((π (z ^ k) - 1) - (k : ℝ) • (π z - 1)) * π z +
          ((k : ℝ) • (π z - 1)) * (π z - 1) := by
      rw [pow_succ, map_mul, Nat.cast_succ, add_smul, one_smul, sub_mul, sub_mul,
        one_mul, mul_sub, mul_one]
      abel
    rw [step, Nat.cast_succ]
    apply (norm_add_le _ _).trans
    have hmul (u : E) : ‖u * π z‖ ≤ ‖u‖ :=
      (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hb z))
    apply (add_le_add ((hmul _).trans ih) (norm_mul_le _ _)).trans
    rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg k)]
    linarith only [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) (sq_nonneg ‖π z - 1‖),
      sq_nonneg ‖π z - 1‖]

end IU17101
