universe u

namespace InvariantsUniversality.GregoryFragment

def HasInternalUnion {D : Type u} (R : D → D → Prop) : Prop :=
  ∀ a, ∃ u, ∀ z, R z u ↔ ∃ x, R x a ∧ R z x

def HasInternalInsert {D : Type u} (R : D → D → Prop) : Prop :=
  ∀ x a, ∃ b, ∀ z, R z b ↔ z=x ∨ R z a

end InvariantsUniversality.GregoryFragment
