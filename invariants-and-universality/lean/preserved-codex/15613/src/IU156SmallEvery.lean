module
public import IU156SmallLower
public import Mathlib.Data.ZMod.Basic

/-! Corollary 15.6.3, p. 303, lines 1258–1261. Adjoin a cyclic direct
factor of order m or, for exponent six, of order two. -/
@[expose] public section
open scoped Cardinal commutatorElement
open Multiplicative
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.Small

variable {c d : Cardinal.{u}}

private theorem cyclic_product_three {G : Type u} [Group G] (h : Three G) (k : ℕ) :
    Three (G × Multiplicative (ZMod k)) := by
  let C := Multiplicative (ZMod k)
  constructor
  · intro x y z t
    apply Prod.ext
    · change MonoidHom.fst G C ⁅⁅⁅x,y⁆,z⁆,t⁆ = 1
      simp only [map_commutatorElement, h.1]
    · change MonoidHom.snd G C ⁅⁅⁅x,y⁆,z⁆,t⁆ = 1
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]
  · obtain ⟨x,y,z,hxyz⟩ := h.2
    refine ⟨(x,1), (y,1), (z,1), fun e => hxyz ?_⟩
    have he := congrArg (MonoidHom.fst G C) e
    rw [map_commutatorElement, map_commutatorElement, map_one] at he
    exact he

private theorem cyclic_product_exact {G : Type u} [Group G] {n : ℕ}
    (h : Exact n G) (k : ℕ) :
    Exact (n.lcm k) (G × Multiplicative (ZMod k)) := by
  constructor
  · rintro ⟨x,y⟩
    have hy : y ^ k = 1 := by
      apply toAdd.injective
      rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [Prod.orderOf_mk]
    exact Nat.lcm_dvd ((orderOf_dvd_iff_pow_eq_one.mpr (h.1 x)).trans (Nat.dvd_lcm_left n k))
      ((orderOf_dvd_iff_pow_eq_one.mpr hy).trans (Nat.dvd_lcm_right n k))
  · obtain ⟨x,hx⟩ := h.2
    refine ⟨(x, ofAdd 1), ?_⟩
    rw [Prod.orderOf_mk, hx, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]

private theorem adjoin {n : ℕ} (hc : ℵ₀ ≤ c) (h : ExLower c d n)
    (k : ℕ) (hk : 0 < k) : ExLower c d (n.lcm k) := by
  intro I Y _ hY hcover
  apply h I Y hY
  intro G _ hG hp
  let C := Multiplicative (ZMod k)
  have hin : Function.Injective (MonoidHom.inl G C) :=
    fun _ _ e => congrArg Prod.fst e
  have hcard : Cardinal.mk (G × C) = c := by
    apply le_antisymm
    · let : NeZero k := ⟨hk.ne'⟩
      have hC : Cardinal.lift.{u} (Cardinal.mk C) ≤ c := by
        rw [Cardinal.mk_congr (toAdd : C ≃ ZMod k), Cardinal.mk_fintype, ZMod.card,
          Cardinal.lift_natCast]
        exact Cardinal.natCast_le_aleph0.trans hc
      rw [Cardinal.mk_prod, Cardinal.lift_uzero, hG]
      exact (mul_le_mul_right hC c).trans_eq (Cardinal.mul_eq_self hc)
    · exact hG.ge.trans (Cardinal.mk_le_of_injective hin)
  obtain ⟨i,e,he⟩ := hcover (G × C) hcard
    ⟨cyclic_product_three hp.1 k, cyclic_product_exact hp.2 k⟩
  exact ⟨i, e.comp (MonoidHom.inl G C), he.comp hin⟩

private theorem exponent_cases (m : ℕ) (hm : 3 ≤ m) :
    m = 3 ∨ m = 6 ∨ 4 ∣ m ∨ 9 ∣ m ∨ ∃ p : ℕ, Nat.Prime p ∧ 5 ≤ p ∧ p ∣ m := by
  by_cases h4 : 4 ∣ m
  · exact .inr (.inr (.inl h4))
  by_cases h9 : 9 ∣ m
  · exact .inr (.inr (.inr (.inl h9)))
  by_cases h6 : m ∣ 6
  · have hle := Nat.le_of_dvd (by decide : 0 < 6) h6
    have hn : m ≠ 5 := fun e => (by decide : ¬ 5 ∣ 6) (e ▸ h6)
    omega
  right; right; right; right
  obtain ⟨k,hk⟩ := Nat.gcd_dvd_left m 6
  have hk1 : k ≠ 1 := by
    intro h
    rw [h, mul_one] at hk
    exact h6 (hk.symm ▸ Nat.gcd_dvd_right m 6)
  obtain ⟨p,hp,hpk⟩ := Nat.exists_prime_and_dvd hk1
  have hpm : p ∣ m := hpk.trans ⟨Nat.gcd m 6, hk.trans (Nat.mul_comm _ _)⟩
  have hpp (h : p ∣ 6) : p * p ∣ m := by
    exact hk.symm ▸ Nat.mul_dvd_mul (Nat.dvd_gcd hpm h) hpk
  refine ⟨p,hp,?_,hpm⟩
  have h2 : p ≠ 2 := by rintro rfl; exact h4 (hpp (by decide))
  have h3 : p ≠ 3 := by rintro rfl; exact h9 (hpp (by decide))
  have hnp : p ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ hp)
  have := hp.two_le
  omega

/-- The covering lower bound for every prescribed exponent in class exactly three. -/
theorem every (hc : ℵ₀ ≤ c) (h3 : ExLower c d 3) (h4 : ExLower c d 4)
    (h9 : ExLower c d 9) (hp : ∀ p : ℕ, Nat.Prime p → 5 ≤ p → ExLower c d p) :
    ∀ m : ℕ, 3 ≤ m → ExLower c d m := by
  intro m hm
  have enlarge {n : ℕ} (h : ExLower c d n) (hd : n ∣ m) : ExLower c d m := by
    have e := adjoin hc h m (by omega)
    rwa [Nat.lcm_eq_right_iff_dvd.mpr hd] at e
  rcases exponent_cases m hm with rfl | rfl | hd | hd | ⟨p,hp',hb,hd⟩
  · exact h3
  · exact adjoin hc h3 2 (by decide)
  · exact enlarge h4 hd
  · exact enlarge h9 hd
  · exact enlarge (hp p hp' hb) hd

#print axioms every
end IU.Root.Ch17.JointGroups.Boundary.Small
