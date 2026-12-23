module
public import JointGroupsArbitraryCyclicStagesExact

@[expose] public section

open scoped Cardinal
universe u
namespace IU.Root.Ch17.JointGroups

/-- Theorem 15.2.1: an arbitrary abelian group is exhausted by increasing
cyclic-sum stages, with no size hypothesis on the group. -/
theorem printed_abelian_cyclic_exhaustion {A : Type u} [AddCommGroup A] :
    ∃ S : AdditiveStages A,
      Nonempty (StageCyclicPresentation A S (max ℵ₀ (Cardinal.mk A))) :=
  abelian_has_cyclic_stages (le_max_left _ _) (le_max_right _ _)

#print axioms printed_abelian_cyclic_exhaustion

end IU.Root.Ch17.JointGroups
