module

public import IU1021ActualEnergyDensityMapBase
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

@[expose] public section
open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory

namespace InvariantsUniversality.InvariantChoice.Concentration1021

noncomputable section

variable {W Z : Type*} [MeasurableSpace W] [MeasurableSpace Z]

/-- The actual positive, finite density locus. For a finite RN density,
excluding infinity changes the positive locus only on a base-null set. -/
def finitePositiveDensityLocus (d : Z → ℝ≥0∞) : Set Z :=
  {z | d z ≠ 0 ∧ d z ≠ ∞}

theorem finitePositiveDensityLocus_measurable (d : Z → ℝ≥0∞) (hd : Measurable d) :
    MeasurableSet (finitePositiveDensityLocus d) :=
  ((hd (measurableSet_singleton (0 : ℝ≥0∞))).compl).inter
    ((hd (measurableSet_singleton (∞ : ℝ≥0∞))).compl)

/-- Set the reciprocal to zero outside the original normalization locus;
in particular no infinity occurs in this weight, even on null points. -/
def finitePositiveDensityReciprocal (d : Z → ℝ≥0∞) : Z → ℝ≥0∞ :=
  (finitePositiveDensityLocus d).indicator fun z => (d z)⁻¹

theorem finitePositiveDensityReciprocal_measurable
    (d : Z → ℝ≥0∞) (hd : Measurable d) :
    Measurable (finitePositiveDensityReciprocal d) :=
  hd.fun_inv.indicator (finitePositiveDensityLocus_measurable d hd)

theorem finitePositiveDensityReciprocal_ne_top (d : Z → ℝ≥0∞) (z : Z) :
    finitePositiveDensityReciprocal d z ≠ ∞ := by
  by_cases hz : z ∈ finitePositiveDensityLocus d
  · rw [finitePositiveDensityReciprocal, Set.indicator_of_mem hz]
    exact ENNReal.inv_ne_top.mpr hz.1
  · rw [finitePositiveDensityReciprocal, Set.indicator_of_notMem hz]
    simp

/-- The independently checked lower-integral constructor is the same
Mathlib measure, not an auxiliary measure with merely equal mass. -/
theorem actualEnergyDensityMeasure_eq_withDensity_1021
    (ν : Measure W) (a : W → ℝ≥0∞) :
    actualEnergyDensityMeasure ν a = ν.withDensity a := by
  ext1 A hA
  rw [actualEnergyDensityMeasure_apply _ _ hA, withDensity_apply _ hA]

/-- An actual pushed density weighted by a base read. The measurable
map is arbitrary; no disintegration or measurable inverse is required. -/
theorem map_withDensity_comp_base_1021 (ν : Measure W)
    (p : W → Z) (hp : Measurable p) (a : Z → ℝ≥0∞) (ha : Measurable a) :
    (ν.withDensity (a ∘ p)).map p = (ν.map p).withDensity a := by
  simpa only [actualEnergyDensityMeasure_eq_withDensity_1021] using
    map_actualEnergyDensityMeasure_comp_base_1021 ν p hp a ha

theorem normalizedSupportMeasure_map_1021 (ν : Measure W) (μ : Measure Z)
    (p : W → Z) (hp : Measurable p) (d : Z → ℝ≥0∞) (hd : Measurable d)
    (hDensity : ν.map p = μ.withDensity d) :
    (ν.withDensity (finitePositiveDensityReciprocal d ∘ p)).map p =
      μ.restrict (finitePositiveDensityLocus d) := by
  rw [map_withDensity_comp_base_1021 ν p hp _ (finitePositiveDensityReciprocal_measurable d hd),
    hDensity, ← withDensity_mul μ hd (finitePositiveDensityReciprocal_measurable d hd),
    ← withDensity_indicator_one (finitePositiveDensityLocus_measurable d hd)]
  congr 1
  funext z
  by_cases hz : z ∈ finitePositiveDensityLocus d
  · simp only [Pi.mul_apply, finitePositiveDensityReciprocal,
      Set.indicator_of_mem hz, Pi.one_apply]
    exact ENNReal.mul_inv_cancel hz.1 hz.2
  · simp only [Pi.mul_apply, finitePositiveDensityReciprocal,
      Set.indicator_of_notMem hz, mul_zero]

/-- Fill only the missing base rows from the fixed original lift. -/
theorem normalizeAndFill_originalMarginal_1021
    (ν ρ : Measure W) (μ : Measure Z) (p : W → Z) (hp : Measurable p)
    (d : Z → ℝ≥0∞) (hd : Measurable d)
    (hDensity : ν.map p = μ.withDensity d) (hρ : ρ.map p = μ) :
    (ν.withDensity (finitePositiveDensityReciprocal d ∘ p) +
      ρ.restrict (p ⁻¹' (finitePositiveDensityLocus d)ᶜ)).map p = μ := by
  have hD := finitePositiveDensityLocus_measurable d hd
  rw [Measure.map_add _ _ hp, normalizedSupportMeasure_map_1021 ν μ p hp d hd hDensity,
    ← Measure.restrict_map hp hD.compl, hρ, Measure.restrict_add_restrict_compl hD]

/-- The normalized part is still carried by the actual event of the
original witness. No new witness measure or changed event is used. -/
theorem normalizeAndFill_originalEvent_restrict_map_1021
    (ν ρ : Measure W) (μ : Measure Z) (p : W → Z) (hp : Measurable p)
    (d : Z → ℝ≥0∞) (hd : Measurable d) (hDensity : ν.map p = μ.withDensity d)
    {C : Set W} (hC : ∀ᵐ x ∂ν, x ∈ C) :
    μ.restrict (finitePositiveDensityLocus d) ≤
      ((ν.withDensity (finitePositiveDensityReciprocal d ∘ p) +
        ρ.restrict (p ⁻¹' (finitePositiveDensityLocus d)ᶜ)).restrict C).map p := by
  let τ := ν.withDensity (finitePositiveDensityReciprocal d ∘ p)
  let σ := ρ.restrict (p ⁻¹' (finitePositiveDensityLocus d)ᶜ)
  have hτC : ∀ᵐ x ∂τ, x ∈ C :=
    (withDensity_absolutelyContinuous ν (finitePositiveDensityReciprocal d ∘ p)).ae_le hC
  have hminor : τ ≤ (τ + σ).restrict C := by
    calc
      τ = τ.restrict C := (Measure.restrict_eq_self_of_ae_mem hτC).symm
      _ ≤ (τ + σ).restrict C :=
        Measure.restrict_mono Subset.rfl (Measure.le_add_right le_rfl)
  calc
    μ.restrict (finitePositiveDensityLocus d) = τ.map p :=
      (normalizedSupportMeasure_map_1021 ν μ p hp d hd hDensity).symm
    _ ≤ ((τ + σ).restrict C).map p := Measure.map_mono hminor hp

end

end InvariantsUniversality.InvariantChoice.Concentration1021
