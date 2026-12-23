module
public import JointGroupsPairingExact
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.Group.TypeTags.Hom

@[expose] public section
open scoped commutatorElement
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

variable {G : Type u} [Group G]
variable {D : Type u} [AddCommGroup D]

theorem ClassTwo.commutator_in_center (hg : ClassTwo G) :
    commutator G ≤ Subgroup.center G := by
  apply Subgroup.commutator_le.mpr
  intro x _ y _
  exact Subgroup.mem_center_iff.mpr (fun z => (hg z x y).eq)

theorem ClassTwo.mul_commutator_left (hg : ClassTwo G) (a b c : G) :
    ⁅a*b,c⁆ = ⁅a,c⁆ * ⁅b,c⁆ := by
  rw [commutatorElement_mul_left_eq_conj_mul,(hg a b c).eq,mul_assoc ⁅b,c⁆ a a⁻¹,mul_inv_cancel,mul_one]
  exact (hg ⁅b,c⁆ a c).eq

theorem ClassTwo.mul_commutator_right (hg : ClassTwo G) (a b c : G) :
    ⁅a,b*c⁆ = ⁅a,b⁆ * ⁅a,c⁆ := by
  rw [commutatorElement_mul_right_eq_mul_conj,mul_assoc ⁅a,b⁆ b ⁅a,c⁆,(hg b a c).eq]
  simp [mul_assoc]

abbrev CenterQuotient (G : Type u) [Group G] := G ⧸ Subgroup.center G

@[instance_reducible] def centerQuotientCommGroup (hg : ClassTwo G) : CommGroup (CenterQuotient G) where
  __ := (inferInstance : Group (G ⧸ Subgroup.center G))
  mul_comm := by
    rintro x y
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) x
    obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) y
    apply commutatorElement_eq_one_iff_mul_comm.mp
    rw [← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr
      (hg.commutator_in_center (Subgroup.commutator_mem_commutator (by trivial) (by trivial)))

def commutatorUnit (a b : G) : commutator G :=
  ⟨⁅a,b⁆,Subgroup.commutator_mem_commutator (by trivial) (by trivial)⟩

def commutatorRawRight (hg : ClassTwo G) (f : commutator G →* Multiplicative D) (a : G) :
    G →* Multiplicative D where
  toFun b := f (commutatorUnit a b)
  map_one' := by rw [show commutatorUnit a 1 = 1 from Subtype.ext (commutatorElement_one_right a),map_one]
  map_mul' := by
    intro b c
    rw [show commutatorUnit a (b*c) = commutatorUnit a b * commutatorUnit a c from
      Subtype.ext (hg.mul_commutator_right a b c),map_mul]

def commutatorRight (hg : ClassTwo G) (f : commutator G →* Multiplicative D) (a : G) :
    CenterQuotient G →* Multiplicative D :=
  QuotientGroup.lift (Subgroup.center G) (commutatorRawRight hg f a) (fun b hb => by
    apply MonoidHom.mem_ker.mpr
    change f (commutatorUnit a b) = 1
    rw [show commutatorUnit a b = 1 from Subtype.ext
      (commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hb a)),map_one])

def commutatorLeft (hg : ClassTwo G) (f : commutator G →* Multiplicative D) :
    G →* CenterQuotient G →* Multiplicative D where
  toFun := commutatorRight hg f
  map_one' := by
    apply MonoidHom.ext
    intro y
    obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) y
    change f (commutatorUnit 1 b) = 1
    rw [show commutatorUnit 1 b = 1 from Subtype.ext (commutatorElement_one_left b),map_one]
  map_mul' := by
    intro a z
    apply MonoidHom.ext
    intro y
    obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) y
    change f (commutatorUnit (a*z) b) = f (commutatorUnit a b) * f (commutatorUnit z b)
    rw [show commutatorUnit (a*z) b = commutatorUnit a b * commutatorUnit z b from
      Subtype.ext (hg.mul_commutator_left a z b),map_mul]

def commutatorDescend (hg : ClassTwo G) (f : commutator G →* Multiplicative D) :
    CenterQuotient G →* CenterQuotient G →* Multiplicative D :=
  QuotientGroup.lift (Subgroup.center G) (commutatorLeft hg f) (fun a ha => by
    apply MonoidHom.mem_ker.mpr
    apply MonoidHom.ext
    intro y
    obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) y
    change f (commutatorUnit a b) = 1
    rw [show commutatorUnit a b = 1 from Subtype.ext
      (commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp ha b).symm),map_one])

def commutatorForm (hg : ClassTwo G) (f : commutator G →* Multiplicative D) :
    Additive (CenterQuotient G) →+ Additive (CenterQuotient G) →+ D where
  toFun a := (commutatorDescend hg f a.toMul).toAdditive
  map_zero' := by
    apply AddMonoidHom.ext
    intro y
    change (commutatorDescend hg f 1 y.toMul).toAdd = 0
    rw [map_one]
    rfl
  map_add' := by
    intro a z
    apply AddMonoidHom.ext
    intro y
    change (commutatorDescend hg f (a.toMul*z.toMul) y.toMul).toAdd =
      (commutatorDescend hg f a.toMul y.toMul).toAdd + (commutatorDescend hg f z.toMul y.toMul).toAdd
    rw [map_mul]
    rfl

theorem commutatorForm_on (hg : ClassTwo G) (f : commutator G →* Multiplicative D) (a b : G) :
    commutatorForm hg f (Additive.ofMul (a : CenterQuotient G)) (Additive.ofMul (b : CenterQuotient G)) =
      (f (commutatorUnit a b)).toAdd := rfl

theorem commutatorForm_alternating (hg : ClassTwo G) (f : commutator G →* Multiplicative D)
    (a : Additive (CenterQuotient G)) : commutatorForm hg f a a = 0 := by
  obtain ⟨b,hb⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) a.toMul
  have he : a = Additive.ofMul (b : CenterQuotient G) := hb.symm
  rw [he,commutatorForm_on,show commutatorUnit b b = 1 from Subtype.ext (commutatorElement_self b),map_one]
  rfl

#print axioms commutatorForm_alternating
end
end IU.Root.Ch17.JointGroups
