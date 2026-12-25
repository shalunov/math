module
public import IU156Geometric
public import Mathlib.Data.Rat.Encodable

/-! Corollary 15.6.3. In characteristic p the geometric sum equals
(u−1)^(p−1). For p ≥ 5 this vanishes, and for p = 3 this is the
nonzero square for the printed generator and input translation 1. -/
@[expose] public section
open scoped Cardinal
open Multiplicative
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.Truncated
noncomputable section

theorem odd_two (p : ℕ) (hp : 3 ≤ p) : NeZero (2 : ZMod p) := by
  constructor
  rw [ne_eq,← Nat.cast_two, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (by decide) hp

theorem finite_size (p : ℕ) [Fact p.Prime] [NeZero (2 : ZMod p)] :
    Cardinal.mk (Seed.{u} (ZMod p)) = ↑(p ^ 4 : ℕ) := by
  rw [Cardinal.mk_congr SemidirectProduct.equivProd]
  change Cardinal.mk (M.{u} (ZMod p) × V.{u} (ZMod p)) = _
  rw [Cardinal.mk_fintype]
  apply congrArg Nat.cast
  simp [M,V,ZMod.card]
  ring

theorem rational_size : Cardinal.mk (Seed.{u} ℚ) ≤ ℵ₀ := by
  rw [Cardinal.mk_congr SemidirectProduct.equivProd]
  change Cardinal.mk (M.{u} ℚ × V.{u} ℚ) ≤ ℵ₀
  exact Cardinal.mk_le_aleph0

theorem kill {p n : ℕ} [Fact p.Prime] (h : p ∣ n)
    {A : Type u} [AddCommGroup A] [Module (ZMod p) A] (x : A) : n • x = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod p), (ZMod.natCast_eq_zero_iff _ _).mpr h,zero_smul]

theorem large_exponent (p : ℕ) [Fact p.Prime] [NeZero (2 : ZMod p)] (hp : 5 ≤ p) :
    Small.Exact p (Seed.{u} (ZMod p)) := by
  have hprime : p.Prime := Fact.out
  have h2 := hprime.dvd_choose_self (by decide : 2 ≠ 0) (by omega)
  have h3 := hprime.dvd_choose_self (by decide : 3 ≠ 0) (by omega)
  have hpw (x : Seed.{u} (ZMod p)) : x ^ p = 1 := by
    apply SemidirectProduct.ext <;> apply toAdd.injective
    · rw [power_left _ (nil_delta _),kill (dvd_refl p),kill h2,kill h3,zero_add,zero_add]
      rfl
    · rw [power_right,kill (dvd_refl p)]
      rfl
  let w : Seed.{u} (ZMod p) := ⟨1,ofAdd ⟨1⟩⟩
  refine ⟨hpw,w,orderOf_eq_prime (hpw w) ?_⟩
  intro h
  exact one_ne_zero (α := ZMod p) (congrArg (fun x : Seed.{u} (ZMod p) => x.right.toAdd.down) h)

local instance : NeZero (2 : ZMod 3) := odd_two 3 le_rfl

theorem cube (x : Seed.{u} (ZMod 3)) :
    x ^ 3 = tr (diff x.right.toAdd (diff x.right.toAdd x.left.toAdd)) := by
  apply SemidirectProduct.ext <;> apply toAdd.injective
  · rw [power_left _ (nil_delta _),show Nat.choose 3 2 = 3 by rfl, Nat.choose_self,
      kill (dvd_refl 3),kill (dvd_refl 3),one_smul,zero_add,zero_add]
    rfl
  · rw [power_right,kill (dvd_refl 3)]
    rfl

theorem exponent_nine : Small.Exact 9 (Seed.{u} (ZMod 3)) := by
  have h (x : Seed.{u} (ZMod 3)) : x ^ 9 = 1 := by
    rw [show (9 : ℕ) = 3 * 3 by rfl,pow_mul,cube,cube]
    have hz (m : M.{u} (ZMod 3)) : diff 0 m = 0 := by rw [diff,shift_zero,sub_self]
    exact congrArg tr (hz _)
  let w : Seed.{u} (ZMod 3) := ⟨ofAdd ⟨1,0,0⟩,ofAdd ⟨1⟩⟩
  refine ⟨h,w,orderOf_eq_prime_pow (p := 3) (n := 1) ?_ (h w)⟩
  rw [pow_one,cube]
  intro he
  have ht := congrArg (fun x : Seed.{u} (ZMod 3) => x.left.toAdd.down.2.2) he
  change (diff (ULift.up 1) (diff (ULift.up 1) (⟨1,0,0⟩ : M.{u} (ZMod 3)))).down.2.2 = 0 at ht
  simp [diff,shift] at ht

#print axioms finite_size
#print axioms rational_size
#print axioms large_exponent
#print axioms exponent_nine
end
end IU.Root.Ch17.JointGroups.Boundary.Truncated
