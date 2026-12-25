import WGroupDefs
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Exponent
import Mathlib.Data.ZMod.QuotientGroup

/-! Relate the word tests to the numerical group invariants. -/
namespace Width
open scoped commutatorElement
universe u
variable {G I : Type u} [Group G] {p : ℕ}

/-- The third term of the lower central series lies in any normal subgroup
containing the triple commutators. The quotient argument does not require
a deletable presentation of G. -/
theorem third_le (N : Subgroup G) [N.Normal] (h : ∀ x y t : G, ⁅⁅x,y⁆,t⁆ ∈ N) :
    (⊤ : Subgroup G).lowerCentralSeries 2 ≤ N := by
  let π := QuotientGroup.mk' N
  have hc : ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ≤
      (Subgroup.center (G ⧸ N)).comap π := by
    apply Subgroup.commutator_le.mpr
    intro x _ y _
    rw [Subgroup.mem_comap, Subgroup.mem_center_iff]
    intro a
    obtain ⟨t, rfl⟩ := (QuotientGroup.mk'_surjective N) a
    apply Eq.symm
    apply commutatorElement_eq_one_iff_mul_comm.mp
    change ⁅π ⁅x,y⁆, π t⁆ = 1
    rw [← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (h x y t)
  apply Subgroup.commutator_le.mpr
  intro x hx y _
  apply (QuotientGroup.eq_one_iff _).mp
  change π ⁅x,y⁆ = 1
  rw [map_commutatorElement]
  exact commutatorElement_eq_one_iff_mul_comm.mpr ((Subgroup.mem_center_iff.mp
    (Subgroup.mem_comap.mp (hc hx))) (π y)).symm

theorem group_exact [Nonempty I] [Fact p.Prime]
    (hp : ∀ x : G, x ^ p = 1) (ho : OneGroup G I) (hd : GroupDiag G I) (ht : ThirdOrder G p) :
    Monoid.exponent G = p ∧ Group.IsNilpotent G ∧ Group.nilpotencyClass G = 3 ∧
    Nat.card ↥((⊤ : Subgroup G).lowerCentralSeries 2) = p := by
  obtain ⟨Q, inst, π, _, two, ker, _⟩ := ho
  obtain ⟨a, b, w, t, diag, _, hwt⟩ := hd
  obtain ⟨z, hz, htr⟩ := ht
  have hc (x y u : G) : ⁅⁅x,y⁆,u⁆ ∈ Subgroup.center G := by
    apply Subgroup.mem_center_iff.mpr
    intro v
    apply Eq.symm
    apply commutatorElement_eq_one_iff_mul_comm.mp
    apply ker
    rw [map_commutatorElement, map_commutatorElement, two]
  let H := (⊤ : Subgroup G).lowerCentralSeries 2
  let N := Subgroup.zpowers z ⊓ Subgroup.center G
  have hn : N ≤ Subgroup.center G := inf_le_right
  have : N.Normal := Subgroup.normal_of_le_center hn
  have hN : H ≤ N := by
    apply third_le
    intro x y u
    refine ⟨?_, hc x y u⟩
    obtain ⟨n, he⟩ := htr x y u
    rw [he]
    exact (Subgroup.zpowers z).pow_mem (Subgroup.mem_zpowers z) n
  have h4 : (⊤ : Subgroup G).lowerCentralSeries 3 = ⊥ :=
    Subgroup.lowerCentralSeries_succ_eq_bot _ (hN.trans hn)
  have h3 : ⁅w,t⁆ ∈ H := by
    obtain ⟨i⟩ := ‹Nonempty I›
    rw [← diag i]
    exact Subgroup.commutator_mem_commutator
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
      (Subgroup.mem_top _)
  have hne : H ≠ ⊥ := fun e => hwt (Subgroup.mem_bot.mp (e ▸ h3))
  have hzcard : Nat.card ↥(Subgroup.zpowers z) = p := (Nat.card_zpowers z).trans hz
  have : Group.IsNilpotent G := Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨3, h4⟩
  refine ⟨Nat.dvd_antisymm (Monoid.exponent_dvd_of_forall_pow_eq_one hp) ?_,
    inferInstance, ?_, ?_⟩
  · rw [← hz]
    exact Monoid.order_dvd_exponent z
  · have upper : Group.nilpotencyClass G ≤ 3 :=
      Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp h4
    have lower : ¬ Group.nilpotencyClass G ≤ 2 :=
      fun e => hne (Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr e)
    omega
  · have h₁ : Subgroup.zpowers ⁅w,t⁆ ≤ H := Subgroup.zpowers_le.mpr h3
    have h₂ : H ≤ Subgroup.zpowers z := hN.trans inf_le_left
    have : Finite (Subgroup.zpowers z) :=
      Nat.finite_of_card_ne_zero (hzcard ▸ (Fact.out : Nat.Prime p).ne_zero)
    have he : Subgroup.zpowers ⁅w,t⁆ = Subgroup.zpowers z := by
      apply Subgroup.eq_of_le_of_card_ge (h₁.trans h₂)
      rw [hzcard, Nat.card_zpowers, orderOf_eq_prime (hp _) hwt]
    have hH := le_antisymm h₂ (he ▸ h₁ : Subgroup.zpowers z ≤ H)
    exact (congrArg (fun S : Subgroup G => Nat.card ↥S) hH).trans hzcard

end Width
