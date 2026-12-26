import IU1077Cover

set_option autoImplicit false
open scoped Classical commutatorElement
namespace IU1077.Cover
noncomputable section
open Subgroup Function

variable {J : Type} [Group J]

/-- Hopf's presentation with F free on the underlying set of J and R the kernel. -/
abbrev numerator (J : Type) [Group J] :=
  (eval J).ker ⊓ _root_.commutator (FreeGroup J)

theorem denominator_le (J : Type) [Group J] : relations J ≤ numerator J :=
  le_inf (rel_le J) (commutator_mono le_top le_top)

abbrev denominator (J : Type) [Group J] :=
  (relations J).subgroupOf (numerator J)

abbrev Multiplier (J : Type) [Group J] := numerator J ⧸ denominator J

theorem derived_image (J : Type) [Group J] :
    (_root_.commutator (FreeGroup J)).map (QuotientGroup.mk' (relations J)) =
      _root_.commutator (E J) := by
  change Subgroup.map _ ⁅(⊤ : Subgroup (FreeGroup J)),(⊤ : Subgroup (FreeGroup J))⁆ = _
  rw [Subgroup.map_commutator,Subgroup.map_top,
    MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective _)]
  rfl

def intoU (J : Type) [Group J] : numerator J →* U J :=
  ((QuotientGroup.mk' (relations J)).comp (numerator J).subtype).codRestrict
    (_root_.commutator (E J)) (fun w => by
      rw [← derived_image]
      exact mem_map.mpr ⟨w.val,w.property.2,rfl⟩)

def ontoKernel (J : Type) [Group J] : numerator J →* (π J).ker :=
  (intoU J).codRestrict _ fun w => MonoidHom.mem_ker.mpr
    (show eval J w.val = 1 from MonoidHom.mem_ker.mp w.property.1)

theorem ontoKernel_surjective : Surjective (ontoKernel J) := by
  intro z
  have hz := (derived_image J).ge z.val.property
  obtain ⟨w,hw,he⟩ := mem_map.mp hz
  have hw' : w ∈ (eval J).ker := by
    apply MonoidHom.mem_ker.mpr
    change toBase J (QuotientGroup.mk' (relations J) w) = 1
    rw [he]
    exact MonoidHom.mem_ker.mp z.property
  exact ⟨⟨w,hw',hw⟩,Subtype.ext (Subtype.ext he)⟩

theorem ker_ontoKernel (J : Type) [Group J] :
    (ontoKernel J).ker = denominator J := by
  apply Subgroup.ext
  intro w
  rw [MonoidHom.mem_ker, ← Subtype.val_inj, ← Subtype.val_inj]
  exact QuotientGroup.eq_one_iff w.val

def hopf (J : Type) [Group J] : Multiplier J ≃* (π J).ker :=
  (QuotientGroup.quotientMulEquivOfEq (ker_ontoKernel J).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ ontoKernel_surjective)

def fromMultiplier [Group.IsPerfect J] (hc : center J = ⊥)
    (m : Multiplier J ≃* FreeCentre) : center (U J) ≃* FreeCentre :=
  ((MulEquiv.subgroupCongr (kernel hc).symm).trans (hopf J).symm).trans m

end
end IU1077.Cover
