import IUWholePrefixClassUpper
import IUPrimeExtensionBorelRanks

namespace InvariantsUniversality.Chapter4.HighSources

open InvariantsUniversality.Chapter4.Interval InvariantsUniversality.PrimeExtension

def PotentialPolishPi.{u, v} {X : Type u} [MeasurableSpace X]
    (E : X → X → Prop) (ξ : Ordinal.{0}) : Prop :=
  ∃ (Z : Type v) (_t : TopologicalSpace Z) (_m : MeasurableSpace Z),
    PolishSpace Z ∧ BorelSpace Z ∧
    ∃ R : Z → Z → Prop, Equivalence R ∧
      PrimePi ξ {p : Z × Z | R p.1 p.2} ∧
      ∃ f : X → Z, Measurable f ∧ ∀ x y, E x y ↔ R (f x) (f y)

def HighAnchor.{v} (L : LadderSystem.{0}) (ξ : Ordinal.{0}) : Prop :=
  ∃ η : Ordinal.{0}, Countable (Set.Iio η) ∧
    ¬ PotentialPolishPi.{0, v} (FS L η).rel ξ

end InvariantsUniversality.Chapter4.HighSources
