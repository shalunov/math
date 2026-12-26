module

public import IU1021UnitEnergyFatouAndActualDensityMeasure
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

@[expose] public section
open MeasureTheory Set
open scoped ENNReal MeasureTheory

namespace InvariantsUniversality.InvariantChoice.Concentration1021

variable {W Z : Type*} [MeasurableSpace W] [MeasurableSpace Z]

/-- Push the checked lower-integral density measure along the actual
base map when the density is read from that base. This is the map step
of the printed normalization, before signed order or RN existence. -/
theorem map_actualEnergyDensityMeasure_comp_base_1021 (ν : Measure W)
    (p : W → Z) (hp : Measurable p) (a : Z → ℝ≥0∞) (ha : Measurable a) :
    (actualEnergyDensityMeasure ν (a ∘ p)).map p =
      actualEnergyDensityMeasure (ν.map p) a := by
  ext1 A hA
  rw [Measure.map_apply hp hA, actualEnergyDensityMeasure_apply _ _ (hp hA),
    actualEnergyDensityMeasure_apply _ _ hA]
  exact (setLIntegral_map (μ := ν) hA ha hp).symm

end InvariantsUniversality.InvariantChoice.Concentration1021
