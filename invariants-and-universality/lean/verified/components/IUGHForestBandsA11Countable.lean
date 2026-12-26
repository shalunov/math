import IUGHForestBandsA11
import Mathlib.MeasureTheory.Constructions.Polish.Basic

namespace IUGHForestBands

/-- Only this specialization uses countability. No measurable root selector is needed. -/
theorem forest_bands_measurable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Countable X] (G : SimpleGraph X) (hG : G.IsAcyclic) (r : ℕ) (hr : 1 ≤ r) :
    ∃ c : X → Bool, Measurable c ∧ ∀ b, GH.Bound G r {x | c x = b} (4 * r) := by
  obtain ⟨c, hc⟩ := forest_bands G hG r hr
  exact ⟨c, measurable_of_countable c, hc⟩

end IUGHForestBands
