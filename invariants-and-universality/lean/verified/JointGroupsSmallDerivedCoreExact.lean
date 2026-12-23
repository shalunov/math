module
public import JointGroupsProductTransportExact

@[expose] public section
open scoped Cardinal commutatorElement Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

def BoundedGroup.isSmallDerived {b : Cardinal.{u}} (G : BoundedGroup b) : Prop :=
  letI := G.group
  Cardinal.mk (commutator G.verts) ≤ 2

def BoundedGroup.isFour {b : Cardinal.{u}} (G : BoundedGroup b) : Prop :=
  letI := G.group
  ExponentDivides 4 G.verts

abbrev SmallDerivedCode (b : Cardinal.{u}) := {G : BoundedGroup b // G.isSmallDerived}
abbrev SmallDerivedFourCode (b : Cardinal.{u}) := {G : BoundedGroup b // G.isSmallDerived ∧ G.isFour}

section CardinalTwo
variable {G : Type u} [Group G] (hG : Cardinal.mk G ≤ 2)

include hG in
theorem two_group_nonone_unique {x y : G} (hx : x ≠ 1) (hy : y ≠ 1) : x = y := by
  let z : G ↪ ULift.{u} Bool := Classical.choice ((Cardinal.le_def _ _).mp
    (hG.trans_eq (show (2 : Cardinal.{u}) = Cardinal.mk (ULift.{u} Bool) from by simp)))
  have h₁ : (z x).down ≠ (z 1).down := fun h => hx (z.injective (ULift.ext h))
  have h₂ : (z y).down ≠ (z 1).down := fun h => hy (z.injective (ULift.ext h))
  refine z.injective (ULift.ext ?_)
  cases hx' : (z x).down <;> cases hy' : (z y).down <;> cases h₀ : (z 1).down <;> simp_all

include hG in
theorem two_group_exponent : ExponentDivides 2 G := by
  intro g
  by_cases h : g = 1
  · simp [h]
  · have hh : g * g ≠ g := fun hf => h (mul_left_cancel (show g*g = g*1 from hf.trans (mul_one g).symm))
    by_contra hn
    have h₂ : g*g ≠ 1 := by simpa only [pow_two] using hn
    exact hh (two_group_nonone_unique hG h₂ h)
end CardinalTwo

theorem classTwo_of_smallDerived {G : Type u} [Group G] (hG : Cardinal.mk (commutator G) ≤ 2) :
    ClassTwo G := by
  intro g x y
  let z := commutatorUnit x y
  by_cases hz : z = 1
  · have h : ⁅x,y⁆ = 1 := congrArg Subtype.val hz
    rw [h]
    exact Commute.one_right _
  · have hn : (commutator G).Normal := inferInstance
    let w : commutator G := ⟨g * z.val * g⁻¹,hn.conj_mem z.val z.property g⟩
    have hw : w ≠ 1 := by
      intro he
      have H : g * z.val * g⁻¹ = 1 := congrArg Subtype.val he
      apply hz
      apply Subtype.ext
      have J := congrArg (fun a : G => g⁻¹ * a * g) H
      simpa [mul_assoc] using J
    have hEq : w = z := two_group_nonone_unique hG hw hz
    have h : g * z.val * g⁻¹ = z.val := congrArg Subtype.val hEq
    exact (mul_inv_eq_iff_eq_mul.mp h)

theorem centerQuotient_two_of_smallDerived {G : Type u} [Group G] (hG : Cardinal.mk (commutator G) ≤ 2) :
    ExponentDivides 2 (CenterQuotient G) := by
  let q := QuotientGroup.mk' (Subgroup.center G)
  intro z
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) z
  rw [← map_pow]
  apply (QuotientGroup.eq_one_iff _).mpr
  apply Subgroup.mem_center_iff.mpr
  intro x
  apply commutatorElement_eq_one_iff_mul_comm.mp
  rw [← (classTwo_of_smallDerived hG g x g).commutatorElement_pow_right]
  exact congrArg Subtype.val (two_group_exponent hG (commutatorUnit x g))

theorem smallDerived_fits_twoColor {G : Type u} [Group G] (hG : Cardinal.mk (commutator G) ≤ 2) :
    ∃ f : commutator G →* Multiplicative (PrimeColor.{u} 2), Function.Injective f := by
  let : CommGroup (commutator G) := derivedCommGroup (classTwo_of_smallDerived hG)
  have hk (x : Additive (commutator G)) : (2 : ℕ) • x = 0 := two_group_exponent hG x.toMul
  obtain ⟨f,hf⟩ := small_exponent_additive_embeds_color (by decide : Nat.Prime 2) hk hG
  exact ⟨f.toMultiplicative,hf⟩

#print axioms classTwo_of_smallDerived
#print axioms centerQuotient_two_of_smallDerived
#print axioms smallDerived_fits_twoColor
end
end IU.Root.Ch17.JointGroups
