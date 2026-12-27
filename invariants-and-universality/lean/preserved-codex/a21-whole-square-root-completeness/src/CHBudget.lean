import CHCopies

/-! Verify the lengths of the complete occurrence windows at the original
guards q' ≤ t R, separately on each side. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Channel
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer

theorem width_guard {D L q l R t : ℕ} (hp : 0 < q) (hr : 0 < R)
    (hD : 40*R ≤ D) (h : D*L*l*q*q ≤ t*R) : 40*q*(L*l) ≤ t := by
  apply Nat.le_of_mul_le_mul_right _ hr
  calc
    _ = (40*R)*L*l*q := by ring
    _ ≤ D*L*l*q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hD))
    _ ≤ _ := (Nat.le_mul_of_pos_right _ hp).trans h

theorem enough_copies {L q l t a : ℕ} (hp : 0 < q) (hL : 0 < L) (hl : 2 ≤ l)
    (hw : 40*q*(L*l) ≤ t) (h : t ≤ a*q+allowance q l t+2*q) :
    5*(L*(l-1)) ≤ a := by
  have h₀ := allowance_mul q l t
  have h₁ : 2*(allowance q l t-2*q) ≤ t := by
    have hk := Nat.mul_le_mul_left (allowance q l t-2*q) hl
    rw [Nat.sub_mul (allowance q l t) (2*q) l] at hk
    omega
  have h₂ := Nat.le_mul_of_pos_right q (Nat.mul_pos hL (by omega : 0 < l))
  apply Nat.le_of_mul_le_mul_right _ hp
  calc
    _ ≤ 5*(L*l)*q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
    _ ≤ _ := by
      have hk : 2*allowance q l t ≤ t+4*q := by omega
      linarith

theorem step_penalty {q l t u R : ℕ} (hp : 0 < q) (hr : 0 < R) (hl : 4*R ≤ l)
    (hw : 32*q*R ≤ t) :
    penalty q l t u + 8*q/↑(t+u) ≤ 1 / (R : ℝ) := by
  have ht : 0 < t+u := Nat.add_pos_left (lt_of_lt_of_le (by positivity) hw) _
  have h₁ := penalty_bound q (by omega : 0 < l) ht
  have hr' : (0:ℝ) < R := by exact_mod_cast hr
  have hl' : 4*(R:ℝ) ≤ l := by exact_mod_cast hl
  have ht' : (0:ℝ) < ↑(t+u) := by exact_mod_cast ht
  have hw' : 32*(q:ℝ)*R ≤ ↑(t+u) := by exact_mod_cast hw.trans (Nat.le_add_right _ u)
  have h₂ : (2:ℝ)/l ≤ 1/(2*R) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    linarith
  have h₃ : (8:ℝ)*q/↑(t+u) ≤ 1/(4*R) := by
    rw [div_le_div_iff₀ ht' (by positivity)]
    linarith
  linarith [show 1/(2*(R:ℝ))+2*(1/(4*R)) = 1/R by field_simp; ring]

theorem cut_big {n c : ℕ} {a : Angle} (X : Replacement.Input n a c) {A : Type}
    (f : Fin (Twist.blocks n a.q * c) → A) {l o t L : ℕ} (hl : 2 ≤ l)
    (hL : 0 < L) (hw : 40*a.q*(L*l) ≤ t)
    (h : o+t ≤ (Decoration.twist n a c l X.w).length) :
    5*(L*(l-1)) ≤ (X.preword f l o t).length := by
  have hd := (X.survives hl o t).2
  unfold Replacement.Input.packet Replacement.Input.middle at hd
  rw [crop_exact h,Replacement.Bank.length] at hd
  apply enough_copies a.pos hL hl hw
  unfold Replacement.Input.preword
  rw [List.length_map]
  omega

theorem rate_floor (n : ℕ) : 6 * Scale.R n ≤ radix n := by
  cases n with
  | zero => exact (by decide : 6*128 ≤ 4096).trans (big 0)
  | succ n =>
    have h₁ := (le_max_left _ _).trans (Scale.separation_parameters n).2.2.2.2.1.le
    have he : n+1 ≤ dim (n+1) := prior _
    have ht : n+1 ≤ Scale.E (n+1) :=
      by rw [Scale.E_eq]; have ht : n+1 < 2^(n+1) := Nat.lt_two_pow_self; omega
    have h₂ : 2^Scale.E (n+1) ≤ radix (n+1) :=
      Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by unfold dim; omega)
    omega

end ToralAbC.Nested.Channel
