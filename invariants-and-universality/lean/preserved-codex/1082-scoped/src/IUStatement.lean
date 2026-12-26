import IUWeak
import IUOrdinal

/-! The complete conclusion of §10.8.2 over two specified stages. -/

namespace IU1082

open InvariantsUniversality.JPCube (Cantor)

variable {M N : ZFSet.{0}}

/-- All three assertions in the printed theorem. The two ordinal formulations
use the internal von Neumann ordinals and their actual ordinal ranks. -/
def Printed (B : RandomModel N) (A : RandomModel M) : Prop :=
  (∀ f : R N → R M, Weak B A f → SourceInclusion A f) ∧
  (∀ b : Cantor, real b ∈ N → (∀ x ∈ R M, ¬ A.InExt x b) →
    ¬ ∃ f : R N → R M, Weak B A f) ∧
  ((∃ f : R N → R M, Weak B A f) →
    (∃ a b, FirstUncountable M a ∧ FirstUncountable N b) ∧
    ∀ a b, FirstUncountable M a → FirstUncountable N b → b ⊆ a ∧ b.rank ≤ a.rank)

end IU1082
