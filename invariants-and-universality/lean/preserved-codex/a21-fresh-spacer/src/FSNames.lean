import FSTwist
import IUInduction

/-! Specialization to the literal decorated stage names. Arbitrary finite
histories and rows are allowed. No lower bound for the core is assumed. -/
noncomputable section
namespace ToralAbC.Symbolic.Spacer
open Decoration Rule

theorem allowance_mul (q l L : ℕ) :
    allowance q l L * l ≤ L + 2 * q * l := by
  unfold allowance
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc (L / (l * q)), Nat.mul_comm q l]
  exact Nat.add_le_add (Nat.div_mul_le_self _ _) le_rfl

theorem penalty_bound (q : ℕ) {l L K : ℕ} (hl : 0 < l) (hk : 0 < L + K) :
    penalty q l L K ≤ 2 / (l : ℝ) + 8 * q / ↑(L + K) := by
  have h : (allowance q l L + allowance q l K) * l ≤ (L + K) + 4 * q * l := by
    rw [Nat.add_mul]
    have h₁ := allowance_mul q l L
    have h₂ := allowance_mul q l K
    nlinarith
  have ht : (↑(allowance q l L + allowance q l K) : ℝ) * l ≤
      ↑(L + K) + 4 * q * l := by exact_mod_cast h
  have hp : (0 : ℝ) < l := by exact_mod_cast hl
  have hn : (0 : ℝ) < ↑(L + K) := by exact_mod_cast hk
  unfold penalty
  rw [div_le_iff₀ hn, add_mul, div_mul_cancel₀ _ hn.ne', div_mul_eq_mul_div,
    ← sub_le_iff_le_add, le_div_iff₀ hp]
  linarith

variable (e : Tolerances) (n : ℕ)

def inputs (w : Word Bits (n+1)) (j : Row e (n+1)) (i : Position e n) :=
  name e true n (prev w) (old e n w j i)

theorem input_lengths (w : Word Bits (n+1)) (j : Row e (n+1)) (i : Position e n) :
    (inputs e n w j i).length = (angle e n).q :=
  (name_length e true n _ _).trans (real_length e n)

theorem stage_twist (w : Word Bits (n+1)) (j : Row e (n+1)) :
    name e true (n+1) w j =
      twist n (angle e n) (columns e n) (ell e n) (inputs e n w j) := by
  rw [name]
  rfl

def stageCore (w : Word Bits (n+1)) (j : Row e (n+1)) (o L : ℕ) :=
  twistCore n (angle e n) (columns e n) (ell e n) (inputs e n w j) o L

/-- Displaced crops of two actual names. Only the latest layer is removed. -/
theorem name_loss (w v : Word Bits (n+1)) (j k : Row e (n+1))
    {o L p K : ℕ} (h : o + L ≤ (angle e (n+1)).q) (h' : p + K ≤ (angle e (n+1)).q) :
    fbar (stageCore e n w j o L) (stageCore e n v k p K) -
      penalty (angle e n).q (ell e n) L K ≤
    fbar (crop (name e true (n+1) w j) o L) (crop (name e true (n+1) v k) p K) := by
  rw [stage_twist, stage_twist]
  apply twist_loss (n := n) (a := angle e n) (c := columns e n) (ell_two n e)
    (input_lengths e n w j) (input_lengths e n v k)
  · rwa [← stage_twist, name_length, real_length]
  · rwa [← stage_twist, name_length, real_length]

theorem name_loss_real (w v : Word Bits (n+1)) (j k : Row e (n+1))
    {o L p K : ℕ} (h : o + L ≤ (angle e (n+1)).q) (h' : p + K ≤ (angle e (n+1)).q)
    (hk : 0 < L + K) :
    fbar (stageCore e n w j o L) (stageCore e n v k p K) -
      (2 / (ell e n : ℝ) + 8 * (angle e n).q / ↑(L + K)) ≤
    fbar (crop (name e true (n+1) w j) o L) (crop (name e true (n+1) v k) p K) := by
  have he := ell_two n e
  exact le_trans (sub_le_sub_left (penalty_bound _ (by omega) hk) _)
    (name_loss e n w v j k h h')

end ToralAbC.Symbolic.Spacer
