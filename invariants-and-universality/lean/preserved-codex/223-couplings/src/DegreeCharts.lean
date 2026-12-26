import BorelCharts
import IUPrintedDegreeLaws855Fused

open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.InvariantChoice.FiniteSlices

namespace RNC

/-- Countably many Borel partial bijections cover exactly tape degree equivalence. -/
theorem degree_charts :
    ∃ c : ℕ → Chart Cantor,
      (∀ n x, x ∈ (c n).s → actualTapeDegreeSame x ((c n).f x)) ∧
      (∀ x y, actualTapeDegreeSame x y → ∃ n, x ∈ (c n).s ∧ (c n).f x = y) :=
  borel_charts actualTapeDegreeSame actualTapeDegreeSame_equivalence
    actualTapeDegreeSame_borel actualTapeDegreeSame_countable

end RNC
