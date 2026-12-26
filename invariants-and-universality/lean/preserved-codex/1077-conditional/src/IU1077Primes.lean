import IU1077Wreath
import Mathlib.Data.Rat.Encodable
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.Ring
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.Torsion
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic

set_option autoImplicit false
open scoped Classical
namespace IU1077
noncomputable section
open Function

abbrev Pr := Set Nat.Primes

/-- Denominators for the additive group of ℤ[P⁻¹]. -/
def allowed (P : Pr) (n : ℕ) : Prop :=
  n ≠ 0 ∧ ∀ p : Nat.Primes, p.val ∣ n → p ∈ P

theorem allowed_mul {P : Pr} {m n : ℕ} (hm : allowed P m) (hn : allowed P n) :
    allowed P (m * n) := by
  refine ⟨mul_ne_zero hm.1 hn.1, fun p h => ?_⟩
  exact (p.property.dvd_mul.mp h).elim (hm.2 p) (hn.2 p)

theorem allowed_one (P : Pr) : allowed P 1 :=
  ⟨one_ne_zero, fun p h => (p.property.not_dvd_one h).elim⟩

def localized (P : Pr) : AddSubgroup ℚ where
  carrier := {x | ∃ n : ℕ, allowed P n ∧ ∃ a : ℤ, (n : ℚ) * x = a}
  zero_mem' := ⟨1, allowed_one P, 0, by simp⟩
  add_mem' := by
    rintro x y ⟨m,hm,a,ha⟩ ⟨n,hn,b,hb⟩
    refine ⟨m*n, allowed_mul hm hn, (n : ℤ)*a + (m : ℤ)*b, ?_⟩
    rw [Nat.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast,
      Int.cast_natCast, ← ha, ← hb]
    ring
  neg_mem' := by
    rintro x ⟨m,hm,a,ha⟩
    exact ⟨m,hm,-a,by rw [mul_neg, ha, Int.cast_neg]⟩

theorem localized_surj (P : Pr) (p : Nat.Primes) :
    Surjective (fun x : localized P => p.val • x) ↔ p ∈ P := by
  constructor
  · intro h
    have hone : (1 : ℚ) ∈ localized P := ⟨1,allowed_one P,1,by simp⟩
    obtain ⟨⟨x,n,hn,a,ha⟩,hx⟩ := h ⟨1,hone⟩
    have hp : (p.val : ℚ) * x = 1 := by
      have e := congrArg (Subtype.val : localized P → ℚ) hx
      rw [AddSubgroup.coe_nsmul, nsmul_eq_mul] at e
      exact e
    apply hn.2 p
    apply Int.natCast_dvd_natCast.mp
    refine ⟨a, Int.cast_injective (α := ℚ) ?_⟩
    rw [Int.cast_natCast, Int.cast_mul, Int.cast_natCast, ← ha, mul_left_comm, hp, mul_one]
  intro h
  have hprime : allowed P p.val := by
    refine ⟨p.property.ne_zero, fun q hq => ?_⟩
    have e : q = p := Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.property p.property).mp hq)
    exact e.symm ▸ h
  rintro ⟨x,n,hn,a,ha⟩
  have hp : (p.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
  have hy : x / p.val ∈ localized P := by
    refine ⟨n*p.val,allowed_mul hn hprime,a,?_⟩
    rw [Nat.cast_mul,mul_assoc,mul_div_cancel₀ _ hp,ha]
  refine ⟨⟨_,hy⟩,Subtype.ext ?_⟩
  rw [AddSubgroup.coe_nsmul, nsmul_eq_mul]
  exact mul_div_cancel₀ x hp

abbrev CentreLaw (P : Pr) := Multiplicative (localized P)

theorem power_surj (P : Pr) (p : Nat.Primes) :
    Surjective (fun x : CentreLaw P => x ^ p.val) ↔ p ∈ P := by
  rw [← localized_surj]
  constructor
  · intro h y
    obtain ⟨x,hx⟩ := h (Multiplicative.ofAdd y)
    exact ⟨x.toAdd, (toAdd_pow x p.val).symm.trans (congrArg Multiplicative.toAdd hx)⟩
  intro h y
  obtain ⟨x,hx⟩ := h y.toAdd
  exact ⟨Multiplicative.ofAdd x,
    (ofAdd_nsmul p.val x).symm.trans (congrArg Multiplicative.ofAdd hx)⟩

theorem power_trivial {P : Pr} (x : CentreLaw P) {n : ℕ} (hn : n ≠ 0)
    (h : x ^ n = 1) : x = 1 := by
  have hx : n • x.toAdd = 0 := (toAdd_pow x n).symm.trans (congrArg Multiplicative.toAdd h)
  have e := congrArg (Subtype.val : localized P → ℚ) hx
  rw [AddSubgroup.coe_nsmul, nsmul_eq_mul] at e
  have he : (x.toAdd : ℚ) = 0 :=
    (mul_eq_zero.mp e).resolve_left (Nat.cast_ne_zero.mpr hn)
  exact Multiplicative.toAdd.injective (Subtype.ext he)

theorem prime_rigidity {P Q : Pr} (e : CentreLaw P ≃* CentreLaw Q) : P = Q := by
  have carry {A B : Type} [Group A] [Group B] (f : A ≃* B) (n : ℕ)
      (h : Surjective (fun x : A => x ^ n)) : Surjective (fun x : B => x ^ n) := by
    intro b
    obtain ⟨a,rfl⟩ := f.surjective b
    obtain ⟨y,rfl⟩ := h a
    exact ⟨f y, (map_pow f y n).symm⟩
  ext p
  rw [← power_surj, ← power_surj]
  exact ⟨carry e _,carry e.symm _⟩

abbrev FreeCentre := Multiplicative (ℕ →₀ ℤ)

/-- Give the actual epimorphism onto each rational localization. -/
theorem exists_present (P : Pr) :
    ∃ f : FreeCentre →* CentreLaw P, Surjective f := by
  obtain ⟨a,ha⟩ := exists_surjective_nat (localized P)
  let f : (ℕ →₀ ℤ) →+ localized P := Finsupp.liftAddHom (fun n => zmultiplesHom _ (a n))
  refine ⟨AddMonoidHom.toMultiplicative f, fun y => ?_⟩
  obtain ⟨n,hn⟩ := ha y.toAdd
  refine ⟨Multiplicative.ofAdd (Finsupp.single n 1), Multiplicative.toAdd.injective ?_⟩
  change f (Finsupp.single n 1) = y.toAdd
  unfold f
  rw [Finsupp.liftAddHom_apply_single, zmultiplesHom_apply,
    one_zsmul, hn]

end
end IU1077
