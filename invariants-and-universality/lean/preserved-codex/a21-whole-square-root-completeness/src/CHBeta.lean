import CHAny

/-! The all-row beta estimate, with losses measured at the actual
program's denominators. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Channel
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer

def beta (n : ℕ) : ℝ := 1 / (Scale.debt n:ℝ)

theorem beta_pos (n : ℕ) : 0 < beta n :=
  one_div_pos.mpr (by exact_mod_cast Scale.debt_pos n)

theorem debt_lower (n : ℕ) : 16 ≤ Scale.debt n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Scale.debt_eq]
    exact ih.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (Scale.p_pos _)))

theorem beta_small (n : ℕ) : beta n ≤ 1/16 :=
  one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast debt_lower n)

theorem beta_step (n : ℕ) :
    beta (n+1) = beta n / (8*(Scale.p (n+1):ℝ)) := by
  unfold beta
  rw [Scale.debt_eq,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv]
  simp only [mul_inv_rev]; ring

theorem debt_guard (n : ℕ) : 8*Scale.debt n ≤ Scale.R n := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    rw [Scale.R_eq]
    have h := Nat.mul_le_mul_right (Scale.debt (n+1))
      (show 8 ≤ 1601*Scale.p (n+1) by have := Scale.p_pos (n+1); omega)
    omega

theorem beta_guard (n : ℕ) : 8*(1/(Scale.R n:ℝ)) ≤ beta n := by
  have hd : (8:ℝ) * Scale.debt n ≤ Scale.R n := by exact_mod_cast debt_guard n
  have hk : (0:ℝ) < Scale.debt n := by exact_mod_cast Scale.debt_pos n
  rw [beta,← mul_div_assoc,div_le_div_iff₀ (by linarith) hk]
  linarith

theorem beta_loss (n : ℕ) : 1/(Scale.R n:ℝ)+1/(Scale.R (n+1):ℝ) ≤ beta n/4 := by
  linarith [beta_guard n,R_step n,(R_recip (n+1)).1]

variable (T : Trees) (e : Tolerances)

theorem all_rows (n : ℕ) : allRows T e n (beta n) := by
  induction n with
  | zero =>
    intro j k hn o t p u hx hy ht hu
    exact (le_trans (beta_small 0) (by norm_num : (1:ℝ)/16 ≤ 1/8)).trans
      (initial_bound T e j k hn o t p u hx hy ht hu)
  | succ n ih =>
    intro j k hn
    let B := bank T e n
    have h := B.rows_transfer (code T (n+1) j) (code T (n+1) k)
      (packets T e n j) (packets T e n k) (guard_R n) (guard_R (n+1))
      (guard_reps T e n) (group_number T e n) (prime_floor n) (beta_pos n)
      ((beta_small n).trans (by norm_num)) (beta_loss n) ((code T (n+1)).injective.ne hn) (by
        intro i x y hxy
        apply ih (sourceRow T e n j x) (sourceRow T e n k y)
        intro he
        apply hxy
        rw [source_formula,source_formula] at he
        exact congrArg (fun z => B.F.oldCode z i) ((backRow T e n).injective he))
    rw [denom,beta_step,packet_twist,packet_twist]
    exact h

end ToralAbC.Nested.Channel
