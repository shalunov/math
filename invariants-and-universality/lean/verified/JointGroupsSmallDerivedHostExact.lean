module
public import JointGroupsSmallDerivedCoreExact

@[expose] public section
open scoped Cardinal commutatorElement
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem nsmul_four_of_two {A : Type u} [AddMonoid A] {x : A} (h : (2 : ℕ) • x = 0) :
    (4 : ℕ) • x = 0 := by
  rw [show (4 : ℕ) = 2*2 from rfl,mul_smul,h,nsmul_zero]

section Host
variable {L R E : Type u} [AddCommGroup L] [AddCommGroup R] [AddCommGroup E]
variable (T : L →+ R →+ PrimeCircle.{u}) (hL : ∀ x : L, (2 : ℕ) • x = 0)

include hL in
theorem twoPairing_derived_card :
    Cardinal.mk (commutator (PairingGroup (passiveTensor (E:=E) T))) ≤ 2 := by
  let i : Multiplicative (PrimeColor.{u} 2) →* PairingGroup (passiveTensor (E:=E) T) :=
    (PairingGroup.activeCenter T).comp (killedBy PrimeCircle.{u} 2).subtype.toMultiplicative
  have hk (x : L) (y : R) : (2 : ℕ) • T x y = 0 := by
    rw [← AddMonoidHom.nsmul_apply,← map_nsmul,hL,map_zero]
    rfl
  have hc : commutator (PairingGroup (passiveTensor (E:=E) T)) ≤ i.range := by
    apply Subgroup.commutator_le.mpr
    intro x _ y _
    let z := T x.left y.right - T y.left x.right
    have hz : (2 : ℕ) • z = 0 := by rw [nsmul_sub,hk,hk,sub_zero]
    refine ⟨Multiplicative.ofAdd (⟨z,mem_killedBy.mpr hz⟩ : PrimeColor.{u} 2),?_⟩
    rw [PairingGroup.commutator_coordinates]
    refine PairingGroup.extensionality ?_ ?_ ?_
    · rfl
    · rfl
    change (z,(0 : E)) = (T x.left y.right,0) - (T y.left x.right,0)
    apply Prod.ext
    · rfl
    · exact (sub_zero (0 : E)).symm
  exact (Cardinal.mk_subtype_le_of_subset hc).trans
    (Cardinal.mk_range_le.trans (primeColor_card (by decide : 0 < (2 : ℕ))).le)

theorem twoPairing_size {b : Cardinal.{u}} (hb : ℵ₀ ≤ b)
    (hLC : Cardinal.mk L ≤ b) (hRC : Cardinal.mk R ≤ b) (hEC : Cardinal.mk E ≤ b) :
    Cardinal.mk (PairingGroup (passiveTensor (E:=E) T)) ≤ b := by
  let e : PairingGroup (passiveTensor (E:=E) T) ≃ (L × R) × (PrimeCircle.{u} × E) :=
    ⟨fun x => ((x.left,x.right),x.center),fun x => ⟨x.1.1,x.1.2,x.2⟩,fun _ => rfl,fun _ => rfl⟩
  have hD := (@Cardinal.mk_le_aleph0 PrimeCircle.{u} primeCircle_countable).trans hb
  simp only [Cardinal.mk_congr e,Cardinal.mk_prod,Cardinal.lift_id]
  exact (mul_le_mul'
    ((mul_le_mul' hLC hRC).trans_eq (Cardinal.mul_eq_self hb))
    ((mul_le_mul' hD hEC).trans_eq (Cardinal.mul_eq_self hb))).trans_eq (Cardinal.mul_eq_self hb)

abbrev FourSlice := PairingGroup.torsionSlice (t:=passiveTensor (E:=E) T) 4
  (fun x => nsmul_four_of_two (hL x))

theorem fourSlice_iff (hR : ∀ x : R, (2 : ℕ) • x = 0) (x : PairingGroup (passiveTensor (E:=E) T)) :
    x ∈ FourSlice (E:=E) T hL ↔ x ^ 4 = 1 := by
  have hk : (2 : ℕ) • passiveTensor (E:=E) T x.left x.right = 0 := by
    rw [← AddMonoidHom.nsmul_apply,← map_nsmul,hL,map_zero]
    rfl
  have hc : (x ^ 4).center = (4 : ℕ) • x.center := by
    rw [PairingGroup.pow_center,show (4 : ℕ).choose 2 = 3*2 by decide,mul_smul,hk,nsmul_zero,add_zero]
  constructor
  · intro h
    exact PairingGroup.extensionality ((PairingGroup.pow_left x 4).trans (nsmul_four_of_two (hL _)))
      ((PairingGroup.pow_right x 4).trans (nsmul_four_of_two (hR _))) (hc.trans h)
  · intro h
    exact hc.symm.trans (congrArg PairingGroup.center h)

theorem fourSlice_exponent (hR : ∀ x : R, (2 : ℕ) • x = 0) :
    ExponentDivides 4 (FourSlice (E:=E) T hL) :=
  fun x => Subtype.ext ((fourSlice_iff T hL hR x.val).mp x.property)

theorem fourSlice_derived_card :
    Cardinal.mk (commutator (FourSlice (E:=E) T hL)) ≤ 2 :=
  (Cardinal.mk_le_of_injective (commutatorMap_injective (FourSlice (E:=E) T hL).subtype
    Subtype.val_injective)).trans (twoPairing_derived_card (E:=E) T hL)

def two_to_four_slice : PrimeSlice (E:=E) 2 T hL →* FourSlice (E:=E) T hL :=
  (PrimeSlice (E:=E) 2 T hL).subtype.codRestrict _ (fun x => nsmul_four_of_two x.property)

theorem two_to_four_injective : Function.Injective (two_to_four_slice (E:=E) T hL) :=
  fun _ _ h => Subtype.ext (congrArg (fun z : FourSlice (E:=E) T hL => z.val) h)

end Host

theorem normalGroup_smallDerived {G : Type u} [Group G] {b : Cardinal.{u}} (h : Cardinal.mk G ≤ b)
    (hd : Cardinal.mk (commutator G) ≤ 2) : (normalGroup G h).isSmallDerived := by
  let : Group (normalGroup G h).verts := (normalGroup G h).group
  let e := (normalGroupIso h).symm
  exact (Cardinal.mk_le_of_injective (commutatorMap_injective e.toMonoidHom e.injective)).trans hd

theorem normalGroup_four {G : Type u} [Group G] {b : Cardinal.{u}} (h : Cardinal.mk G ≤ b)
    (hp : ExponentDivides 4 G) : (normalGroup G h).isFour := by
  let : Group (normalGroup G h).verts := (normalGroup G h).group
  let e := normalGroupIso h
  exact exponent_map e.toMonoidHom e.surjective hp

#print axioms twoPairing_derived_card
#print axioms fourSlice_iff
#print axioms fourSlice_derived_card
end
end IU.Root.Ch17.JointGroups
