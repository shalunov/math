import SILabels

/-! The actual width, multiplicity, and denominator used from depth one to two. -/
noncomputable section
namespace ToralAbC.Symbolic.DepthTwo
open Rule Spacer Replacement Feldman Finset DepthOne
open scoped Classical

variable (e : Tolerances)
abbrev bands := stripes e 1
abbrev tags := Rows.count 1 (height e 1)
abbrev slabs := Expansion.count (shape 1) (bands e) (tags e)
abbrev scaleOne := (shape 1).scale
abbrev fineLen := span 8 (tags e * slabs e) scaleOne
abbrev reps := ell e 1 - 1
abbrev turn := reps e * Rule.length e 1
abbrev cellLen := reps e * fineLen e

theorem slot_eq : Rule.length e 1 =
    bands e * Expansion.width (shape 1) (bands e) (tags e) := by
  have h : columns e 1 = Expansion.width (shape 1) (bands e) (tags e) :=
    congrArg (fun F => F.c.val) (realized_rule 1 e)
  exact congrArg (bands e * ·) h

theorem fine_eq : fineLen e = Expansion.L (shape 1) (bands e) (tags e) :=
  Expansion.period_eq (shape 1) (D := bands e) (K := tags e)

theorem columns_eq : slabs e * fineLen e = Rule.length e 1 :=
  (Expansion.total_eq (shape 1) (D := bands e) (K := tags e)).trans (slot_eq e).symm

theorem min_slabs : 4096 ≤ slabs e := by
  have hd : 4 ≤ bands e := Rows.blocks_ge 1 (angle e 1)
  have hh : (shape 1).H * (shape 1).H = 4 := rfl
  have hp : (shape 1).N ^ 2 ∣ Expansion.B (shape 1) (bands e) (tags e) :=
    Expansion.span_pow _ _
  have hb := (show 256 ≤ (shape 1).N ^ 2 by decide).trans
    (Nat.le_of_dvd (Expansion.Bpos _ _ _) hp)
  unfold slabs Expansion.count
  rw [hh]
  exact Nat.mul_le_mul hd (Nat.mul_le_mul_right 4 hb)

theorem ell_min : 1091 ≤ ell e 1 := by
  have h : 9*(ell e 0)^2+2 ≤ ell e 1 := fast 0 e
  have h' := Nat.pow_le_pow_left (ell_large e) 2
  omega

theorem reps_pos : 0 < reps e := by
  have := ell_min e
  unfold reps
  omega

theorem fine_pos : 0 < fineLen e :=
  Nat.mul_pos (pow_pos (by decide : 0 < (8:ℕ)) _) (shape 1).scale_pos

theorem turn_eq : turn e = cellLen e * slabs e := by
  unfold turn cellLen
  rw [← columns_eq, Nat.mul_comm (slabs e), Nat.mul_assoc]

theorem turn_min : 4096 * cellLen e ≤ turn e := by
  rw [turn_eq, Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (min_slabs e)

theorem turn_big : 4096 ≤ turn e :=
  (Nat.le_mul_of_pos_right 4096 (Nat.mul_pos (reps_pos e) (fine_pos e))).trans (turn_min e)
end ToralAbC.Symbolic.DepthTwo
