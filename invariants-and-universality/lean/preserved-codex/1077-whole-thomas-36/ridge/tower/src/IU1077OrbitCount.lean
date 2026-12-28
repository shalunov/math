import IU1077OrbitSlots
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Alphabet
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] {x y : G}
theorem slot_meet (h : PrimeOrbit y) (ny : y ≠ 1)
    {s : Slots x} {t : Slots y} (e : slot x s = slot y t) :
    (⟨y,ny⟩ : {z : G // z ≠ 1}) ∈ range (slot x) := by
  apply slot_member
  have k : MulAut.conj s.1.out s.2.val.val = MulAut.conj t.1.out t.2.val.val := congrArg Subtype.val e
  have l : MulAut.conj (s.1.out⁻¹*t.1.out) t.2.val.val = s.2.val.val := by
    rw [map_mul,MulAut.mul_apply,← k,← MulAut.mul_apply,← map_mul,inv_mul_cancel,map_one]
    rfl
  have n : t.2.val.val ≠ 1 := fun f => t.2.property (Subtype.ext f)
  have m : y ∈ zpowers t.2.val.val := (h.eq_power t.2.val.property n).2.ge (mem_zpowers y)
  obtain ⟨i,hi⟩ := mem_zpowers_iff.mp m
  refine ⟨s.1.out⁻¹*t.1.out,?_⟩
  conv => rhs; arg 2; rw [← hi]
  rw [map_zpow,l]
  exact zpow_mem s.2.val.property _

theorem missing_one (G : Type) [Group G] [Finite G] :
    Nat.card {x : G // x ≠ 1} + 1 = Nat.card G := by
  let := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,← Fintype.card_option]
  exact Fintype.card_congr (Equiv.optionSubtypeNe (1 : G))

variable [Finite G]
theorem slot_card (x : G) :
    Nat.card (Slots x) + Nat.card (G ⧸ zpowers x) = Nat.card G := by
  rw [Slots,Nat.card_prod,← Nat.mul_succ,Nat.succ_eq_add_one,missing_one,
    ← Subgroup.card_eq_card_quotient_mul_card_subgroup]

theorem slot_large (h : PrimeOrbit x) : Nat.card G ≤ 2*Nat.card (Slots x) := by
  have l : 1 ≤ Nat.card {y : zpowers x // y ≠ 1} := by
    have := missing_one (zpowers x)
    rw [Nat.card_zpowers] at this
    have := h.prime.one_lt
    omega
  have z := Nat.mul_le_mul_left (Nat.card (G ⧸ zpowers x)) l
  rw [Nat.mul_one,← Nat.card_prod] at z
  have := slot_card x
  unfold Slots at *
  omega

end
end IU1077.Alphabet
