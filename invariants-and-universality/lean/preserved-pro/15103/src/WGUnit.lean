import WDot
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.SetTheory.Cardinal.Finsupp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! The four-block unitriangular group of block sizes 1, #I, 1, 1.
All off-diagonal coordinates have finite total support. -/

noncomputable section
namespace Width
open Width15103 Cardinal
open scoped commutatorElement
universe u

@[ext] structure UTri (I : Type u) (p : ℕ) where
  a : I →₀ ZMod p
  b : I →₀ ZMod p
  c : ZMod p
  d : ZMod p
  e : I →₀ ZMod p
  z : ZMod p

namespace UTri
variable {I : Type u} {p : ℕ} [Fact p.Prime]

instance : One (UTri I p) := ⟨⟨0,0,0,0,0,0⟩⟩
instance : Mul (UTri I p) where
  mul x y :=
    ⟨x.a + y.a, x.b + y.b, x.c + y.c,
      x.d + y.d + dot x.a y.b, x.e + y.e + y.c • x.b,
      x.z + y.z + x.d * y.c + dot x.a y.e⟩
instance : Inv (UTri I p) where
  inv x :=
    ⟨-x.a, -x.b, -x.c, -x.d + dot x.a x.b, -x.e + x.c • x.b,
      -x.z + x.d * x.c + dot x.a x.e - dot x.a x.b * x.c⟩

theorem one_def : (1 : UTri I p) = ⟨0,0,0,0,0,0⟩ := rfl
theorem mul_def (x y : UTri I p) : x * y =
    ⟨x.a + y.a, x.b + y.b, x.c + y.c,
      x.d + y.d + dot x.a y.b, x.e + y.e + y.c • x.b,
      x.z + y.z + x.d * y.c + dot x.a y.e⟩ := rfl
theorem inv_def (x : UTri I p) : x⁻¹ =
    ⟨-x.a, -x.b, -x.c, -x.d + dot x.a x.b, -x.e + x.c • x.b,
      -x.z + x.d * x.c + dot x.a x.e - dot x.a x.b * x.c⟩ := rfl

instance : Group (UTri I p) where
  mul_assoc x y z := by
    apply UTri.ext <;>
      simp [mul_def, add_smul, smul_add, mul_add, smul_eq_mul, mul_comm] <;> abel
  one_mul x := by simp [mul_def, one_def]
  mul_one x := by simp [mul_def, one_def]
  inv_mul_cancel x := by
    apply UTri.ext <;>
      simp [mul_def, one_def, inv_def, mul_add, mul_comm]
    abel

theorem pow_formula (x : UTri I p) (n : ℕ) :
    x ^ n =
      ⟨(n : ZMod p) • x.a, (n : ZMod p) • x.b, n * x.c,
       n * x.d + (n.choose 2 : ZMod p) * dot x.a x.b,
       (n : ZMod p) • x.e + (n.choose 2 : ZMod p) • (x.c • x.b),
       n * x.z + (n.choose 2 : ZMod p) * (x.d * x.c + dot x.a x.e) +
         (n.choose 3 : ZMod p) * (dot x.a x.b * x.c)⟩ := by
  induction n with
  | zero => simp [one_def, Nat.choose]
  | succ n ih =>
    rw [pow_succ, ih, mul_def, Nat.choose_succ_succ n 2, Nat.choose_succ_succ n 1]
    apply UTri.ext <;>
      simp [add_smul, mul_add, smul_smul, smul_eq_mul, mul_comm] <;> first | (solve | abel) | ring

theorem choose_vanish {k : ℕ} (hk : k + 1 < p) : (p.choose (k+1) : ZMod p) = 0 := by
  have h : p ∣ p.choose (k+1) * (k+1) := by
    have h₀ := Nat.add_one_mul_choose_eq (p - 1) k
    rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at h₀
    rw [← h₀]
    exact Nat.dvd_mul_right _ _
  apply (ZMod.natCast_eq_zero_iff _ _).mpr
  exact ((Fact.out : Nat.Prime p).dvd_mul.mp h).resolve_right
    (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k) hk)

theorem pow_prime (hp : 3 < p) (x : UTri I p) : x ^ p = 1 := by
  rw [pow_formula, choose_vanish (k := 1) (p := p) (by omega), choose_vanish (k := 2) hp]
  simp [one_def]

end UTri
end Width
