module
public import JointGroupsSmallDivisibleExact
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.QuotientGroup.Basic

@[expose] public section
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem cyclic_embeds_atom (A : Type u) [AddCommGroup A] (hA : IsAddCyclic A) :
    ∃ f : A →+ ULift.{u} RationalDivisibleAtom, Function.Injective f := by
  obtain ⟨x,hx⟩ := isAddCyclic_iff_exists_zmultiples_eq_top.mp hA
  let e := zmultiplesHom A x
  have he : Function.Surjective e := fun y =>
    AddSubgroup.mem_zmultiples_iff.mp (by rw [hx]; trivial)
  let z := rationalOrderTag (addOrderOf x)
  let F := zmultiplesHom (ULift.{u} RationalDivisibleAtom) ⟨z⟩
  have hker : e.ker = F.ker := by
    ext n
    change n • x = 0 ↔ n • ULift.up z = 0
    rw [← addOrderOf_dvd_iff_zsmul_eq_zero]
    have hz : (n • ULift.up.{u} z = 0) ↔ n • z = 0 :=
      ⟨fun H => congrArg ULift.down H,fun H => ULift.ext H⟩
    rw [hz,← addOrderOf_dvd_iff_zsmul_eq_zero,rationalOrderTag_order]
  let E := QuotientAddGroup.liftEquiv e.ker he rfl
  let g := (QuotientAddGroup.lift e.ker F hker.le).comp E.symm.toAddMonoidHom
  exact ⟨g,((QuotientAddGroup.injective_lift_iff e.ker F hker.le).mpr hker).comp E.symm.injective⟩

#print axioms cyclic_embeds_atom
end
end IU.Root.Ch17.JointGroups
