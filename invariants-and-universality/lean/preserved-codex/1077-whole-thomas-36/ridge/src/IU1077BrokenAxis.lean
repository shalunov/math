import IU1077StraightPower
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Alphabet
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] (W : Alphabet G) {δ : ℕ} (hh : W.FourPoint δ)
    {a : G} (big : 12*δ+4 ≤ W.d 1 a) (best : ∀ y : G, W.d 1 a ≤ W.d y (a*y))

include hh big best
theorem power_increment (n : ℕ) :
    W.d 1 (a^n) + W.d 1 a ≤ W.d 1 (a^(n+1)) + 6*δ := by
  have long := W.move_twice hh big best
  induction n with
  | zero => rw [pow_zero,W.d_zero.mpr rfl,pow_one]; omega
  | succ n ih =>
    have e := hh 1 (a^(n+1)) (a^n) (a^(n+2))
    rw [W.pow_gap a n 2,W.pow_gap a (n+1) 1,W.d_symm (a^(n+1)) (a^n),W.pow_gap,pow_one] at e
    change W.d 1 (a^(n+1)) + W.d 1 a ≤ W.d 1 (a^(n+2)) + 6*δ
    omega

/-- The defect does not accumulate as more segments are concatenated. -/
theorem no_backtrack (n m : ℕ) :
    W.d 1 (a^n) + W.d 1 (a^m) ≤ W.d 1 (a^(n+m)) + 8*δ := by
  cases n with
  | zero => rw [pow_zero,W.d_zero.mpr rfl,Nat.zero_add m]; omega
  | succ n =>
    have e := hh 1 (a^(n+1)) (a^n) (a^(n+1+m))
    rw [W.pow_gap _ (n+1) m,W.d_symm (a^(n+1)) (a^n),W.pow_gap _ n 1,pow_one,
      show n+1+m = n+(m+1) by omega,W.pow_gap _ n (m+1)] at e
    have p := W.power_increment hh big best n
    have q := W.power_increment hh big best m
    rw [show n.succ+m = n+(m+1) by omega]
    omega

end
end IU1077.Alphabet
