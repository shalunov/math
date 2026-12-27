import Lean
set_option warningAsError true
namespace ToralAbC.Nested.Descent.Shift.Paired.Native
/-- Actual block count is four times the selected even-stripe index count. -/
theorem one_eighth_actual (H C Q L : Nat) (hL : 8 ≤ L) :
    Q * (4 * (H * Q)) * C * L * Q ≤
      8 * (Q * (H * Q) * C * (L-4) * Q) := by
  have h : 4 * L ≤ 8 * (L - 4) := by omega
  have h' := Nat.mul_le_mul_right (Q * (H * Q) * C * Q) h
  simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h'

#print axioms one_eighth_actual
end ToralAbC.Nested.Descent.Shift.Paired.Native
