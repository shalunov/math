import Solution.Parameters

/-! ## The least odd repetition count and the order of the sample bound -/
noncomputable section
namespace Cube.Stat
open Real
def repetitions (ε : ℝ) := 2 * ⌈(1000 * log (200/ε)-1)/2⌉₊ + 1
def enough (n : ℕ) (ε η : ℝ) := ⌈samples n ε η (repetitions ε)⌉₊

theorem repetitions_spec (ε : ℝ) :
    Odd (repetitions ε) ∧ rounds ε (repetitions ε) ∧
      ∀ a, Odd a → rounds ε a → repetitions ε ≤ a := by
  unfold repetitions rounds
  refine ⟨⟨_,rfl⟩,?_,?_⟩
  · push_cast
    linarith [Nat.le_ceil ((1000 * log (200/ε)-1)/2)]
  · rintro a ⟨k,rfl⟩ h
    push_cast at h
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.ceil_le.mpr (by linarith))) _

variable {n : ℕ} {ε η : ℝ}
theorem sample_order (hn : 0 < n) (he : 0 < ε) (he' : ε < 1)
    (hp : 0 < η) (hp' : η < 1) :
    (enough n ε η : ℝ) ≤
      3000000000 * (n * (log (2/ε))^2 + log (1/η)) / ε := by
  let x := log (2/ε)
  let a := repetitions ε
  have hx : 1/2 ≤ x := by
    have h := one_sub_inv_le_log_of_pos (show 0 < 2/ε by positivity)
    rw [inv_div] at h
    unfold x
    linarith
  have hx0 : 0 ≤ x := by linarith
  have hz : 2 ≤ 2/ε := (le_div_iff₀ he).mpr (by linarith)
  have h₁ : log (200/ε) ≤ 8*x := by
    have l : 200/ε ≤ (2/ε)^8 := by
      rw [show 200/ε = 100*(2/ε) by ring,show (8:ℕ) = 7+1 from rfl,pow_succ]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact le_trans (by norm_num : (100:ℝ) ≤ 2^7) (pow_le_pow_left₀ (by norm_num) hz _)
    have h := Real.log_le_log (by positivity) l
    rw [Real.log_pow] at h
    simpa [x] using h
  have h₂ : x ≤ log (200/ε) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by norm_num) he.le)
  have ha : (a:ℝ) ≤ 8004*x := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ (1000 * log (200/ε)-1)/2 by linarith)
    unfold a repetitions
    push_cast
    linarith
  have ap : (0:ℝ) < a := by unfold a repetitions;positivity
  have h₃ : log (200 * exp 1 * a / ε) ≤ 8012*x := by
    rw [show 200 * exp 1 * a / ε = (200/ε)*exp 1*a by ring,
      log_mul (by positivity) ap.ne',log_mul (by positivity) (by positivity),log_exp]
    linarith [log_le_sub_one_of_pos ap]
  have h₄ : log (2/η) ≤ 1+log (1/η) := by
    rw [show 2/η = 2*(1/η) by ring,log_mul (by norm_num) (by positivity)]
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have h₅ : 0 ≤ log (1/η) := log_nonneg ((one_le_div hp).mpr hp'.le)
  have h₆ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₇ : 1/4 ≤ (n:ℝ)*x^2 := by
    have q := mul_le_mul_of_nonneg_right h₆ (sq_nonneg x)
    nlinarith
  have main : 2*(n:ℝ)*a*log (200 * exp 1 * a / ε) ≤ 2*n*(8004*x)*(8012*x) :=
    (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by positivity)) (by positivity))
  let y := samples n ε η a
  have sn : 0 ≤ y := by
    have l : 0 ≤ log (200 * exp 1 * a / ε) := by
      have h : 1 ≤ (a:ℝ) := by unfold a repetitions;push_cast;linarith [Nat.cast_nonneg (α:=ℝ) ⌈(1000 * log (200/ε)-1)/2⌉₊]
      apply log_nonneg
      rw [le_div_iff₀ he]
      nlinarith [Real.add_one_le_exp 1,mul_le_mul_of_nonneg_right (Real.add_one_le_exp 1) (show (0:ℝ) ≤ a by positivity)]
    have h : 0 ≤ log (2/η) := log_nonneg ((le_div_iff₀ hp).mpr (by linarith))
    unfold y samples
    positivity
  apply le_trans (Nat.ceil_lt_add_one sn).le
  change (20/ε) * (2*n*a*log (200*exp 1*a/ε)+log (2/η)) + 1 ≤
    3000000000*(n*x^2+log (1/η))/ε
  rw [le_div_iff₀ he,add_mul,one_mul,mul_right_comm,div_mul_cancel₀ _ he.ne']
  linarith only [main,h₄,h₅,h₇,he']
end Cube.Stat
