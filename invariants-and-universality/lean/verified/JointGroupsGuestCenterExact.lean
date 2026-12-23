module
public import JointGroupsCommutatorFormExact
public import JointGroupsCenterCarrierExact

@[expose] public section
open scoped Cardinal commutatorElement IsMulCommutative
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

variable {G : Type u} [Group G]
variable {D : Type u} [AddCommGroup D] [DivisibleBy D ℤ]

def coreInCenter (G : Type u) [Group G] : AddSubgroup (Additive (Subgroup.center G)) where
  carrier := {x | (x.toMul : G) ∈ commutator G}
  zero_mem' := (commutator G).one_mem
  add_mem' := (commutator G).mul_mem
  neg_mem' := (commutator G).inv_mem

def coreToDerived (G : Type u) [Group G] : coreInCenter G →+ Additive (commutator G) where
  toFun x := Additive.ofMul ⟨x.val.toMul.val,x.property⟩
  map_zero' := rfl
  map_add' := fun _ _ => rfl

theorem coreToDerived_injective (G : Type u) [Group G] :
    Function.Injective (coreToDerived G) := by
  intro x y h
  apply Subtype.ext
  change x.val.toMul = y.val.toMul
  apply Subtype.ext
  exact congrArg (fun z : Additive (commutator G) => z.toMul.val) h

def commutatorCentralMark (hg : ClassTwo G) (a b : G) : Subgroup.center G :=
  ⟨⁅a,b⁆,hg.commutator_in_center (commutatorUnit a b).property⟩

theorem guest_center_in_fixed_carrier (hg : ClassTwo G) {b : Cardinal.{u}} (hG : Cardinal.mk G ≤ b)
    (f : commutator G →* Multiplicative D) (hf : Function.Injective f) :
    ∃ s : Subgroup.center G →* Multiplicative (D × SmallDivisible b), Function.Injective s ∧
      ∀ a d : G, s (commutatorCentralMark hg a d) = Multiplicative.ofAdd ((f (commutatorUnit a d)).toAdd,0) := by
  let g : coreInCenter G →+ D := f.toAdditive.comp (coreToDerived G)
  have hgi : Function.Injective g := hf.comp (coreToDerived_injective G)
  have hcard : Cardinal.mk (Additive (Subgroup.center G)) ≤ b :=
    (Cardinal.mk_subtype_le _).trans hG
  obtain ⟨s,hs,he⟩ := fixed_center_carrier hcard (coreInCenter G) g hgi
  refine ⟨s.toMultiplicative,hs,?_⟩
  intro a d
  let z : coreInCenter G :=
    ⟨Additive.ofMul (commutatorCentralMark hg a d),(commutatorUnit a d).property⟩
  exact he z

#print axioms guest_center_in_fixed_carrier
end
end IU.Root.Ch17.JointGroups
