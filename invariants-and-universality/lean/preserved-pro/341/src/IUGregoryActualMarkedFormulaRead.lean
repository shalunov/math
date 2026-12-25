import IUGregoryActualCanonicalDirectSetTruth
import IUGregoryActualOriginalMarkedSymbolTest

universe u

namespace InvariantsUniversality.GregoryFragment

/-- A single actual marked raw root for an original formula. The
truth field uses the same arbitrary carrier, relation tape, and
finite assignment on both sides; numeral zero in arity two is
the only normalization premise. -/
structure ActualMarkedFormulaRead {E : ℕ→ℕ→Bool} (nums : ℕ→ℕ)
    (B : RawBank) {n : ℕ} (p : Formula n) where
  root : ℕ
  typed : TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n 0 root
  marked : B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) n (root+4)
  truth : ∀ (D : Type u) (I : RelationTape D),
    (∀ a : Fin 2→D,I 2 (nums 0) a ↔ a 0=a 1) →
    ∀ t : Fin n→D,
      DirectSetTruth (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3)
        n I 0 root t true ↔ p.realize (fun k l a=>I k (nums (l+1)) a) t

end InvariantsUniversality.GregoryFragment
