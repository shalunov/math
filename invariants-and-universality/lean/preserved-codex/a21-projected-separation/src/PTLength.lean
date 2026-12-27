import PTRoster

/-! Lower bounds on actual complete occurrence counts after deleting fresh
markers and discarding the two possible partial occurrences. -/
noncomputable section
namespace ToralAbC.Symbolic.DepthTwo
open Rule Spacer Replacement Feldman Finset DepthOne
open scoped Classical

variable (e : Tolerances)

def pairLabel (h : Word Bits 1) (i : Row e 1) := (h,i)

abbrev traceList (w : Word Bits 2) (j : Row e 2) (o t : ℕ) :=
  projected e 1 (pairLabel e) w j o t

theorem allowance_floor (q l t : ℕ) (hl : 0 < l) :
    allowance q l t ≤ t/l + 2*q := by
  have hb := allowance_mul q l t
  rw [← Nat.sub_le_iff_le_add]
  apply (Nat.le_div_iff_mul_le hl).mpr
  rw [Nat.sub_mul]
  omega

variable (w v : Word Bits 2) (j k : Row e 2) {o t p u : ℕ}

theorem kept_length (h : o + t ≤ (angle e 2).q) :
    t ≤ (angle e 1).q * (traceList e w j o t).length + t/ell e 1 + 4 * (angle e 1).q := by
  have hp : o + t ≤
      (Decoration.twist 1 (angle e 1) (columns e 1) (ell e 1) (actual e 1 w j).w).length :=
    h.trans_eq (actual_size e 1 w j).symm
  have hx := ((actual e 1 w j).survives (ell_two 1 e) o t).2
  unfold Input.packet Input.middle at hx
  rw [crop_exact hp, Bank.length, Nat.mul_comm] at hx
  have hc := allowance_floor (angle e 1).q (ell e 1) t
    (lt_of_lt_of_le (by decide) (ell_two 1 e))
  unfold traceList projected Input.preword
  rw [List.length_map]
  omega

theorem kept_sum (h : o + t ≤ (angle e 2).q) (h' : p + u ≤ (angle e 2).q) :
    t+u - (t+u)/ell e 1 - 8*(angle e 1).q ≤ (angle e 1).q *
      ((traceList e w j o t).length + (traceList e v k p u).length) := by
  have hx := kept_length e w j h
  have hy := kept_length e v k h'
  have hc : t / ell e 1 + u / ell e 1 ≤ (t+u)/ell e 1 := by
    apply (Nat.le_div_iff_mul_le (lt_of_lt_of_le (by decide) (ell_two 1 e))).mpr
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self ..) (Nat.div_mul_le_self ..)
  rw [Nat.mul_add]
  omega

theorem turn_denom : (angle e 1).q * turn e ≤ (angle e 2).q := by
  rw [denom e 1]
  have ht : turn e ≤ Rule.length e 1 * ell e 1 := by
    unfold turn reps
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.sub_le ..)
  rw [Nat.mul_comm (angle e 1).q]
  exact Nat.mul_le_mul_right _ (ht.trans (Nat.le_mul_of_pos_right _ (angle e 1).pos))

theorem kept_turn (h : o + t ≤ (angle e 2).q) (ht : (angle e 2).q ≤ t * 16) :
    turn e ≤ 32 * (traceList e w j o t).length := by
  have hk := kept_length e w j h
  have hq := (turn_denom e).trans ht
  have hl := (Nat.mul_le_mul_left (t / ell e 1) (ell_min e)).trans
    (Nat.div_mul_le_self t (ell e 1))
  have hb := Nat.mul_le_mul_left (angle e 1).q (turn_big e)
  apply Nat.le_of_mul_le_mul_left _ (angle e 1).pos
  rw [Nat.mul_left_comm _ 32]
  omega

theorem kept_pos (h : o + t ≤ (angle e 2).q) (ht : (angle e 2).q ≤ t * 16) :
    0 < (traceList e w j o t).length := by
  have := (turn_big e).trans (kept_turn e w j h ht)
  omega

theorem length_guards (h : o + t ≤ (angle e 2).q) (h' : p + u ≤ (angle e 2).q)
    (ht : (angle e 2).q ≤ t * 16) (hu : (angle e 2).q ≤ u * 16) :
    let S := (traceList e w j o t).length + (traceList e v k p u).length
    turn e ≤ 16*S ∧ 256*cellLen e ≤ S := by
  have hx := kept_turn e w j h ht
  have hy := kept_turn e v k h' hu
  have hc := turn_min e
  dsimp only
  constructor <;> omega
end ToralAbC.Symbolic.DepthTwo
