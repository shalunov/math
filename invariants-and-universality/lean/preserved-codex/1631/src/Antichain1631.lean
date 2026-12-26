import ReflectionMix

set_option autoImplicit false
set_option warningAsError true
namespace IU1631
universe u

/-- An antichain in the forcing order consists of pairwise disjoint positive elements. -/
def IsAntichainBV {B : Type u} [CompleteBooleanAlgebra B] (A : Set B) : Prop :=
  ⊥ ∉ A ∧ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Disjoint a b

end IU1631
