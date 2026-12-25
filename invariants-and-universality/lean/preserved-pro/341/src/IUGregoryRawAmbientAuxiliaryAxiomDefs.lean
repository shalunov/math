import IUGregoryNativeRawPairAndRunValueStock

open Set Function
open scoped Classical

namespace InvariantsUniversality.GregoryFragment

def RawAmbientChoice (R : ℕ→ℕ→Prop) : Prop :=
  ∀ a,(∀ x,R x a→∃ y,R y x) → ∃ g,∀ x,R x a→∃! y,R y x ∧ RawRunValue R g x y

def RawAmbientEverySetCountable (R : ℕ→ℕ→Prop) (omega : ℕ) : Prop :=
  ∀ a,∃ d g,
    (∀ x,R x d→R x omega) ∧
    (∀ p,R p g→∃ x,R x d ∧ ∃ y,R y a ∧ ModelsSetPair R p x y) ∧
    (∀ x,R x d→∃! y,R y a ∧ RawRunValue R g x y) ∧
    ∀ y,R y a→∃ x,R x d ∧ RawRunValue R g x y

end InvariantsUniversality.GregoryFragment
