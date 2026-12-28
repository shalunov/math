import IU1077OldLift
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Alphabet
noncomputable section
open Function Subgroup Set

structure PrimeOrbit {G : Type} [Group G] (x : G) : Prop where
  prime : Nat.Prime (orderOf x)
  odd : Odd (orderOf x)
  rigid : SelfNormal x

variable {G : Type} [Group G] {x y : G} (h : PrimeOrbit x)

include h
theorem PrimeOrbit.regular : IsOfFinOrder x := isOfFinOrder_iff_pow_eq_one.mpr
  ⟨_,h.prime.pos,pow_orderOf_eq_one _⟩

theorem PrimeOrbit.eq_power (m : y ∈ zpowers x) (n : y ≠ 1) :
    orderOf y = orderOf x ∧ zpowers y = zpowers x := by
  have : Fact (Nat.Prime (orderOf x)) := ⟨h.prime⟩
  have o : orderOf y = orderOf x := orderOf_eq_prime (by
    obtain ⟨i,rfl⟩ := mem_zpowers_iff.mp m
    rw [← zpow_natCast,← zpow_mul,mul_comm i,zpow_mul,zpow_natCast,pow_orderOf_eq_one,one_zpow]) n
  have := h.regular.finite_zpowers
  exact ⟨o,Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr m)
    (by rw [Nat.card_zpowers,Nat.card_zpowers,o])⟩

theorem PrimeOrbit.power (m : y ∈ zpowers x) (n : y ≠ 1) : PrimeOrbit y := by
  obtain ⟨o,e⟩ := h.eq_power m n
  refine ⟨by rw [o]; exact h.prime,by rw [o]; exact h.odd,?_⟩
  intro z hz
  rw [e]
  apply h.rigid
  rw [← e]
  have mx : x ∈ zpowers y := by rw [e]; exact mem_zpowers _
  obtain ⟨i,hi⟩ := mem_zpowers_iff.mp mx
  rw [← hi,map_zpow]
  exact zpow_mem hz _

theorem PrimeOrbit.image (u : MulAut G) : PrimeOrbit (u x) := by
  have o : orderOf (u x) = orderOf x := u.orderOf_eq x
  refine ⟨by rw [o]; exact h.prime,by rw [o]; exact h.odd,?_⟩
  intro z hz
  obtain ⟨k,rfl⟩ := u.surjective z
  obtain ⟨i,hi⟩ := mem_zpowers_iff.mp hz
  have m : k ∈ zpowers x := h.rigid k (mem_zpowers_iff.mpr ⟨i,u.injective (by
    rw [map_zpow,MulAut.conj_apply,map_mul,map_mul,map_inv,hi]
    rfl)⟩)
  obtain ⟨j,rfl⟩ := mem_zpowers_iff.mp m
  rw [map_zpow]
  exact zpow_mem (mem_zpowers _) _

theorem PrimeOrbit.conjugate (e : IsConj x y) : PrimeOrbit y := by
  obtain ⟨z,rfl⟩ := isConj_iff.mp e
  exact h.image (MulAut.conj z)

end
end IU1077.Alphabet
