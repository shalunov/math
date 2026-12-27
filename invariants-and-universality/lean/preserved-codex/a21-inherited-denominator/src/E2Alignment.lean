import E2Worked

/-! Two kinds of demand. A printed power of two may be used as a divisor
of a larger aligned window count, which also includes the old denominator. -/
noncomputable section
namespace ToralAbC.Nested.Budget
open Window

def aligned (n : ℕ) (a : Angle) (u : ℕ) := Twist.blocks n a.q * 2^u
def unitLength (u A : ℕ) := 2^(A-(u+1))

theorem aligned_pos (n : ℕ) (a : Angle) (u : ℕ) : 0 < aligned n a u :=
  Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _) a.pos) (pow_pos (by decide) _)

theorem length_eq (n : ℕ) (a : Angle) {u A : ℕ} (hu : u+1 ≤ A) :
    total n a A = aligned n a u * width (prime n) (unitLength u A) := by
  have hx : (2:ℕ)^A = 2^u * 2 * unitLength u A := by
    rw [unitLength,← pow_succ,← pow_add,Nat.add_sub_of_le hu]
  rw [total,columns,hx,aligned,width_eq];ring

theorem aligned_cut (n : ℕ) (a : Angle) {u A : ℕ} (hu : u+1 ≤ A) :
    Layout (prime n) (aligned n a u) (unitLength u A) (total n a A) :=
  layout (aligned_pos _ _ _) (Scale.p_pos _) (pow_pos (by decide) _) (length_eq n a hu)

theorem aligned_divides (n : ℕ) (a : Angle) {u A : ℕ} (hu : u+1 ≤ A) :
    2 * aligned n a u * prime n ^ 2 ∣ total n a A := (aligned_cut n a hu).2.1

theorem printed_cut (n : ℕ) (a : Angle) {u A : ℕ}
    (hu : u+1 ≤ A) (hj : windowExponent n ≤ u) :
    Scale.Jmin n ∣ aligned n a u ∧
    Layout (prime n) (Scale.Jmin n) (Twist.blocks n a.q * unitLength (windowExponent n) A)
      (total n a A) := by
  refine ⟨dvd_mul_of_dvd_right (pow_dvd_pow 2 hj) _,?_⟩
  have hd : 0 < Twist.blocks n a.q := Nat.mul_pos (pow_pos (by decide) _) a.pos
  apply layout (pow_pos (by decide) _) (Scale.p_pos _) (Nat.mul_pos hd (pow_pos (by decide) _))
  rw [length_eq n a (show windowExponent n+1 ≤ A by omega),aligned,width_eq,width_eq]
  change _ = 2^windowExponent n * _
  unfold prime unitLength
  ring

theorem sizes_divides (n : ℕ) (a : Angle) (S : Sizes) {u A : ℕ}
    (hd : S.D = Twist.blocks n a.q) (he : S.U = 2^u) (hu : u+1 ≤ A) :
    2*S.J*prime n^2 ∣ total n a A := by
  rw [Sizes.J,hd,he];exact aligned_divides n a hu

end ToralAbC.Nested.Budget
