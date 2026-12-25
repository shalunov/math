import IUGregoryCanonicalDeltaWFPartCore
import IUGregoryActualCanonicalSharedTypedRawShape

open Set Function
open scoped Classical
universe u

namespace InvariantsUniversality.GregoryFragment

def SeparatesBoundedPredicates {D : Type u} (R : D → D → Prop) : Prop :=
  ∀ n (q : DeltaFormula (n+1)) (params : Fin n → D) a,
    ∃ b, ∀ x, R x b ↔ R x a ∧ q.realize R (Fin.snoc params x)

def CollectsBoundedOverTuple {D : Type u} (R : D → D → Prop) : Prop :=
  ∀ n (q : DeltaFormula (n+2)) (s : Fin n → D) a,
    (∀ x, R x a → ∃ z, q.realize R (Fin.append s ![x,z])) →
      ∃ W, ∀ x, R x a → ∃ z, R z W ∧ q.realize R (Fin.append s ![x,z])

end InvariantsUniversality.GregoryFragment
