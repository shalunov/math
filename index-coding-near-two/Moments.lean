module

public import CutBasis

/-! Finite-difference cut comparison. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 580000
noncomputable section

namespace CutBridge
open Finset
variable {V : Type*} [AddCommGroup V]


def run : ℕ → (ℤ → ℝ) → ℤ → ℝ
  | 0, g, x => g x
  | T+1, g, x => (run T g (x+1) + run T g (x-1)) / 2

lemma run_mono {g h : ℤ → ℝ} (le : ∀ x, g x ≤ h x) (T : ℕ) (x : ℤ) :
    run T g x ≤ run T h x := by
  induction T generalizing x with
  | zero => exact le x
  | succ T ih =>
    rw [run, run]
    linarith [ih (x+1), ih (x-1)]

lemma run_mul (a : ℝ) (g : ℤ → ℝ) (T : ℕ) (x : ℤ) :
    run T (fun y => a * g y) x = a * run T g x := by
  induction T generalizing x with
  | zero => rfl
  | succ T ih => rw [run, run, ih, ih]; ring

lemma run_add (g h : ℤ → ℝ) (T : ℕ) (x : ℤ) :
    run T (fun y => g y + h y) x = run T g x + run T h x := by
  induction T generalizing x with
  | zero => rfl
  | succ T ih => rw [run, run, run, ih, ih]; ring

lemma run_const (a : ℝ) (T : ℕ) (x : ℤ) : run T (fun _ => a) x = a := by
  induction T generalizing x with
  | zero => rfl
  | succ T ih => rw [run, ih, ih]; ring

lemma run_two (T : ℕ) (x : ℤ) : run T (fun y => (y:ℝ)^2) x = (x:ℝ)^2 + T := by
  induction T generalizing x with
  | zero => simp [run]
  | succ T ih => rw [run, ih, ih]; push_cast; ring

lemma run_four (T : ℕ) (x : ℤ) : run T (fun y => (y:ℝ)^4) x =
    (x:ℝ)^4 + 6*T*(x:ℝ)^2 + 3*(T:ℝ)^2 - 2*T := by
  induction T generalizing x with
  | zero => simp [run]
  | succ T ih => rw [run, ih, ih]; push_cast; ring

def drift (T : ℕ) := run T (fun y => |(y:ℝ)|) 0

lemma drift_lower {k : ℕ} (hk : 0 < k) : (k:ℝ)^3 ≤ 8 * drift (k^6) := by
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  let H : ℝ := 2 * (k:ℝ)^3
  have hp : 0 ≤ H := by unfold H; positivity
  have pt (x : ℤ) : H^2 * (x:ℝ)^2 ≤ H^3 * |(x:ℝ)| + (x:ℝ)^4 := by
    rcases le_total |(x:ℝ)| H with h | h
    · have hz := mul_le_mul_of_nonneg_left h (show 0 ≤ H^2 * |(x:ℝ)| by positivity)
      nlinarith [congrArg (fun y : ℝ => H^2 * y) (sq_abs (x:ℝ)), sq_nonneg ((x:ℝ)^2)]
    · have hh : H^2 ≤ (x:ℝ)^2 := by
        rw [← sq_abs (x:ℝ)]
        exact pow_le_pow_left₀ hp h _
      nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg (x:ℝ)),
        show 0 ≤ H^3 * |(x:ℝ)| by positivity]
  have hh := run_mono pt (k^6) 0
  rw [run_mul, run_add, run_mul, run_two, run_four] at hh
  unfold H at hh
  push_cast at hh
  apply (mul_le_mul_iff_right₀ (show 0 < (k:ℝ)^9 by positivity)).mp
  unfold drift
  linarith [show 0 ≤ (k:ℝ)^6 by positivity]

end CutBridge
