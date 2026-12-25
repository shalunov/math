import IUGregoryActualOriginalMarkedSymbolTest
import IUGregoryCanonicalDeltaWFPartCore
import Mathlib.Data.Fin.VecNotation

open Set Function

universe u

namespace InvariantsUniversality.GregoryFragment

/-- One real admissible indexed family is represented by a single
bounded matrix, its actual parameter, and a raw index set. The type
and mark witnesses refer to the same physical roots selected by the
matrix, not arbitrary members of an external function roster. -/
structure ActualOriginalIndexedTheory {E : ℕ→ℕ→Bool} (nums : ℕ→ℕ)
    (B : RawBank) (n J : ℕ) where
  typeParam : ℕ
  q : DeltaFormula 5
  typedMarked : ∀ i, rawMem E i J → ∀ p y z,
    q.realize (rawMem E) ![i,typeParam,p,y,z] →
    TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n 0 p ∧
      B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) n (p+4)

namespace ActualOriginalIndexedTheory

variable {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {n J : ℕ}
    (T : ActualOriginalIndexedTheory (E:=E) nums B n J)

/-- The literal source q-root test. Numeric evidence is not treated
as an additional formula or as a second relation-tape assignment. -/
def typeRoots (i : ℕ) : Set ℕ :=
  {p | ∃ y z, T.q.realize (rawMem E) ![i,T.typeParam,p,y,z]}

theorem typedMarked_of_mem_typeRoots {i p : ℕ} (hi : rawMem E i J)
    (hp : p ∈ T.typeRoots i) :
    TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n 0 p ∧
      B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) n (p+4) := by
  obtain ⟨y,z,h⟩ := hp
  exact T.typedMarked i hi p y z h

end ActualOriginalIndexedTheory

/-- A real common A-finite packet: every actual member is one
literal Kuratowski pair of an admitted index and a recognized root.
There is no external finite-list or independent per-index choice. -/
def RawTaggedTypeCut {D : Type u} (R : D→D→Prop) (J : D)
    (types : D→Set D) (cut : D) : Prop :=
  ∀ row, R row cut → ∃ i p, R i J ∧ p ∈ types i ∧ ModelsSetPair R row i p

end InvariantsUniversality.GregoryFragment
