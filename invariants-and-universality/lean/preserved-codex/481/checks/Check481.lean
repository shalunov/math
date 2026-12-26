import IU481PotentialInterface

open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Chapter4.HighSources

universe v
#check PotentialPolishPi
#check HighAnchor
#check ∀ L : LadderSystem.{0}, ∀ ξ : Ordinal.{0},
  1 ≤ ξ → Countable (Set.Iio ξ) → HighAnchor.{v} L ξ
#print axioms PotentialPolishPi
#print axioms HighAnchor
