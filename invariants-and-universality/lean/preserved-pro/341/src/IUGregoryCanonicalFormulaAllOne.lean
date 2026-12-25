import IUGregoryCanonicalFragmentLanguageCore

open Set Function
open scoped Classical
universe u

namespace InvariantsUniversality.GregoryFragment

def Formula.allOne {n : ℕ} (p : Formula (n+1)) : Formula n := p.neg.existsOne.neg

theorem Formula.realize_allOne {D : Type u} (R : RelationTape D) {n : ℕ}
    (p : Formula (n+1)) (t : Fin n → D) :
    p.allOne.realize R t ↔ ∀ a, p.realize R (Fin.snoc t a) := by
  simp [Formula.allOne,Formula.realize]

end InvariantsUniversality.GregoryFragment
