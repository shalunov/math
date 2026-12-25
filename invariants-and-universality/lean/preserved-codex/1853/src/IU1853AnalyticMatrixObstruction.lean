import IU1853BorelFailure
import IU1853ThreeColourFailure
import IU1853MillikenObstruction

open Set Function MeasureTheory

namespace InvariantsUniversality.Return.CountableSeparation

open Milliken

/-- The precise remaining obstruction for the printed pair. If separation
fails, a binary level coloring admits a sequence of strictly increasing
heights on which no tuple of roots supports a monochromatic matrix
dominating the next selected level. This conclusion refers to every
possible height of the matrix, not just the selected heights. -/
theorem printed_1853_analytic_matrix_obstruction {N : Type*} [Countable N]
    (I : PrintedIdeal N) (hF : IsFrechet I) (ha : AnalyticSet (analyticIdealCodes I))
    (hb : AnalyticSet (analyticIdealCodes (polar I))) (hn : ¬ IsCountablySeparated I) :
    ∃ (n : ℕ) (c : (Front n → BinNode) → Bool) (l : ℕ → ℕ), StrictMono l ∧
      ∀ (j : ℕ) (r : Front n → BinNode), (∀ i,(r i).length = l j) →
        ∀ b : Bool, ¬ DenseLevelMatrix c r (l (j+1)) b := by
  obtain ⟨u,_,hm,hd⟩ := printed_1853_strong_tree_obstruction I hF ha hb hn
  obtain ⟨O,ho,hbad⟩ := bad_fiber_of_three_colour (strongTreeColour I u) hm hd
  exact matrix_failure_of_front_failure (front_failure_of_borel ho hbad)

#print axioms printed_1853_analytic_matrix_obstruction

end InvariantsUniversality.Return.CountableSeparation
