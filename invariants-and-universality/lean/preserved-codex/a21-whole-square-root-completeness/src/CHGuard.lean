import CHLast

/-! Twisted cut scale of Kunde §5.3, equation (5.11). On the
first level use R 1. On later levels the square root is on ell alone. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Channel
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer
variable (T : Trees) (e : Tolerances)

def twistedScale : ℕ → ℕ
  | 0 => 1
  | 1 => Scale.R 1
  | n+2 => ⌊Real.sqrt (reps T e n) * (bank T e n).k * ((θ T e n).q:ℝ)^2⌋₊

theorem scale_bound (n : ℕ) : twistedScale T e (n+2) ≤ (θ T e (n+1)).q := by
  have hl : (1:ℝ) ≤ reps T e n := by exact_mod_cast (by decide : 1 ≤ 2).trans (reps_two T e n)
  have hs : Real.sqrt (reps T e n) ≤ (reps T e n:ℝ) := by
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith,by nlinarith⟩
  rw [twistedScale,denom]
  apply Nat.floor_le_of_le
  have hh := mul_le_mul_of_nonneg_right hs (show 0 ≤ ((bank T e n).k:ℝ)*((θ T e n).q:ℝ)^2 by positivity)
  push_cast at hh ⊢
  linarith only [hh]

theorem turn_guard {n a : ℕ}
    (ha : (θ T e (n+2)).q ≤ a*twistedScale T e (n+2)) : turn T e (n+1) ≤ a := by
  apply Nat.le_of_mul_le_mul_right _ (θ T e (n+1)).pos
  rw [turn,← denom]
  exact ha.trans (Nat.mul_le_mul_left _ (scale_bound T e n))

theorem twisted_separation (t : ℕ) :
    ∃ α : ℝ, 0 < α ∧ ∀ n ≥ born T (t+1), ∀ h : t+1 ≤ Variable.rank T n,
      ∀ j k : Row T n, π T h j ≠ π T h k →
      ∀ o a p b : ℕ, o+a ≤ (θ T e n).q → p+b ≤ (θ T e n).q →
      (θ T e n).q ≤ a*twistedScale T e n → (θ T e n).q ≤ b*twistedScale T e n →
      α < fbar (crop (decorated T e n j) o a) (crop (decorated T e n k) p b) := by
  refine ⟨marginAt T t,margin_pos T t,?_⟩
  intro n _ h j k hne o a p b ho hp ha hb
  match n with
  | 0 => exact False.elim (Nat.not_succ_le_zero _ h)
  | 1 => exact separated T e t 1 h j k hne o a p b ho hp ha hb
  | n+2 => exact on_turn T e h j k hne ho hp (turn_guard T e ha) (turn_guard T e hb)

end ToralAbC.Nested.Channel
