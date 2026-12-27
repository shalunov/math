import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import DDNativeAddress
set_option warningAsError true
namespace ToralAbC.Nested.DualGauge.Native
theorem rotate_frac (P Q m : Nat) (hQ : 0 < Q) (u : ℝ) :
    (m : ℝ) * ((P : ℝ) / Q) + u / Q =
      (((m*P)/Q : Nat) : ℝ) + (((m*P)%Q : Nat) + u) / Q := by
  have hcast := congrArg (fun v : Nat => (v : ℝ)) (Nat.mod_add_div (m*P) Q)
  push_cast at hcast
  have hQ' : (Q : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hQ
  field_simp
  linarith
theorem real_grid_coordinate (k q W sheet z t : ℕ)
    (hk : 0 < k) (hq : 0 < q) (hW : 0 < W) (u : ℝ) :
    (((k*W*sheet+W*z+t : ℕ) : ℝ)+u) / (k*W*q) =
      (sheet : ℝ) / q + ((z : ℝ)+(t+u)/W) / (k*q) := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hq
  have hW' : (W : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hW
  push_cast
  field_simp
  ring
/-- The coordinate before applying the exact stage h: integer deck shift,
old sheet, physical within-sheet box, and its normalized microtime. -/
theorem unwrapped_torus_coordinate (k l q p i z t : ℕ)
    (hz : z < k) (ht : t < l*q) (hq : 0 < q) (u : ℝ) :
    let W := l*q
    let D := k*W
    let Q := D*q
    let P := p*D+1
    let m := D*i+z*W+t
    (m : ℝ)*((P : ℝ)/Q)+u/Q =
      (((m*P)/Q : Nat) : ℝ)+(((m*p+i)%q : Nat) : ℝ)/q+
      ((z : ℝ)+(t+u)/W)/(k*q) := by
  intro W D Q P m
  have hW : 0 < W := Nat.zero_lt_of_lt ht
  have hk : 0 < k := Nat.zero_lt_of_lt hz
  have hD : 0 < D := Nat.mul_pos hk hW
  have hQ : 0 < Q := Nat.mul_pos hD hq
  have hr : z*W+t < D := by
    have hh := Nat.mul_le_mul_right W (Nat.succ_le_of_lt hz)
    rw [Nat.succ_mul] at hh
    change z*W+t < k*W
    omega
  have hm : m = D*i+(z*W+t) := Nat.add_assoc ..
  have h := address_raw D q p i (z*W+t) hr hq
  rw [←hm] at h
  change (m*P)%Q = D*((m*p+i)%q)+(z*W+t) at h
  have h' : (m*P)%Q = k*W*((m*p+i)%q)+W*z+t := by
    rw [h]
    change k*W*((m*p+i)%q)+(z*W+t) = _
    ac_rfl
  rw [rotate_frac P Q m hQ, h']
  rw [show (Q : ℝ) = (k : ℝ)*W*q by simp [Q,D,Nat.cast_mul]]
  rw [real_grid_coordinate k q W ((m*p+i)%q) z t hk hq hW]
  ring
#print axioms unwrapped_torus_coordinate
#print axioms rotate_frac
#print axioms real_grid_coordinate
end ToralAbC.Nested.DualGauge.Native

