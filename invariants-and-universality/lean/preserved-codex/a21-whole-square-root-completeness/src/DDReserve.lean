import DDKeep

/-! A summably thin guard is still much wider than the inverse radix,
and many copies fit within it at every stage. -/
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel DualGauge Decoration
open scoped Classical

theorem large_radix (n : ℕ) : 8*2^n ≤ radix n := by
  have hn : n+3 ≤ Scale.E n := by
    induction n with
    | zero => decide
    | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (Scale.E_mono (Nat.lt_succ_self n)))
  rw [show 8*2^n = 2^(3+n) by rw [pow_add]; rfl]
  exact Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 3+n ≤ dim n-n by unfold dim; omega)

theorem many_R (n : ℕ) : 128*2^n ≤ Scale.R n := by
  induction n with
  | zero => simpa using R_large 0
  | succ n ih => rw [pow_succ]; have := R_triple n; omega

variable (T : Trees) (e : Tolerances)

def depth (n : ℕ) := copiesAt T e n / 2^n
def guardTicks (n : ℕ) := slots T e n * depth T e n

theorem deep (n : ℕ) : 24 ≤ depth T e n := by
  unfold depth copiesAt
  rw [Nat.le_div_iff_mul_le (by positivity)]
  have hh := many_R (n+1)
  rw [pow_succ] at hh
  have := DualGauge.many_copies T e n
  omega

theorem slots_pos (n : ℕ) : 0 < slots T e n := Nat.pow_pos (by have := big n; omega)

theorem guard_size (n : ℕ) : 24*slots T e n ≤ guardTicks T e n := by
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ (deep T e n)

theorem guard_pos (n : ℕ) : 0 < guardTicks T e n :=
  Nat.mul_pos (slots_pos T e n) (by have := deep T e n; omega)

theorem guard_small (n : ℕ) : 2^n * guardTicks T e n ≤ ticksAt T e n := by
  unfold guardTicks depth ticksAt
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)

theorem above_chance (n z : ℕ) (hz : guardTicks T e n ≤ 2*z) :
    2*ticksAt T e n < z*radix n := by
  have hp : 0 < 2^n := by positivity
  have ht : copiesAt T e n < 2^n*(depth T e n+1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  have hh : copiesAt T e n < 2^n*(2*depth T e n) :=
    ht.trans_le (Nat.mul_le_mul_left _ (by have := deep T e n; omega))
  have hl := Nat.mul_lt_mul_of_pos_left hh (slots_pos T e n)
  unfold ticksAt
  unfold guardTicks at hz
  calc
    _ < 2*(slots T e n*(2^n*(2*depth T e n))) := Nat.mul_lt_mul_of_pos_left hl (by decide)
    _ = (slots T e n*depth T e n)*(4*2^n) := by ring
    _ ≤ (2*z)*(4*2^n) := Nat.mul_le_mul_right _ hz
    _ = z*(8*2^n) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (large_radix n)

end ToralAbC.Nested.Descent.Shift.Paired
