import IUGregoryCanonicalRawTarskiTables

open Set Function
open scoped Classical
universe u v

namespace InvariantsUniversality.GregoryFragment

/-- Actual dependency of a raw Tarski entry; atoms have no children.
The second coordinate is a code slot in its own arity. -/
def RawBank.Depends (D : RawBank) (a b : ℕ×ℕ) : Prop :=
  match D.inst b.1 b.2 with
  | .neg j => a=(b.1,j)
  | .conjunction => ∃ j, a=(b.1,D.conjunct b.1 b.2 j)
  | .existsOne j => a=(b.1+1,j)
  | _ => False

end InvariantsUniversality.GregoryFragment
