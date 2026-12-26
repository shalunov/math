module

public import IU1021ActualSignedBandNormalization
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

@[expose] public section
open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory

namespace InvariantsUniversality.InvariantChoice.Concentration1021

noncomputable section

variable {W Z : Type*} [MeasurableSpace W] [MeasurableSpace Z]

/-- The discarded infinite-density set is null for the actual fixed base.
The original strictly positive RN carrier is not replaced by a bounded
or pointwise draw. -/
theorem finitePositiveDensityLocus_rnDeriv_ae_1021
    (κ μ : Measure Z) [IsFiniteMeasure κ] :
    finitePositiveDensityLocus (κ.rnDeriv μ) =ᵐ[μ]
      {z | 0 < κ.rnDeriv μ z} := by
  filter_upwards [Measure.rnDeriv_ne_top κ μ] with z hz
  change (κ.rnDeriv μ z ≠ 0 ∧ κ.rnDeriv μ z ≠ ∞) = (0 < κ.rnDeriv μ z)
  exact propext ⟨fun h => pos_iff_ne_zero.mpr h.1, fun h => ⟨ne_of_gt h, hz⟩⟩

/-- The original finite positive sublaw gives an actual lift in the same
signed band and with the same marginal. Its restriction to the same cell
has every non-null base piece carried by the original positive sublaw. -/
theorem originalPositiveCell_has_sameBand_fixedMarginalLift_1021
    (H : Submodule ℝ (SignedMeasure W)) (hi : PositiveIdealPart1021 H)
    (hc : SignedTVClosed1021 H)
    (μ : Measure Z) [IsFiniteMeasure μ] (p : W → Z) (hp : Measurable p)
    (ρ ν : Measure W) [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    (hρH : ρ.toSignedMeasure ∈ H) (hρ : ρ.map p = μ)
    (hνH : ν.toSignedMeasure ∈ H) (hν : ν.map p ≪ μ)
    {C : Set W} (hνC : ∀ᵐ x ∂ν, x ∈ C) :
    ∃ π : Measure W, ∃ hπ : IsFiniteMeasure π,
      π.map p = μ ∧ @Measure.toSignedMeasure W _ π hπ ∈ H ∧
      ν.map p ≪ (π.restrict C).map p := by
  let _ : IsFiniteMeasure (ν.map p) := Measure.isFiniteMeasure_map ν p
  let d := (ν.map p).rnDeriv μ
  have hd : Measurable d := Measure.measurable_rnDeriv (ν.map p) μ
  have hDensity : ν.map p = μ.withDensity d :=
    (Measure.withDensity_rnDeriv_eq (ν.map p) μ hν).symm
  obtain ⟨π, hπ, hπCore, hπMap, hπBand⟩ :=
    normalizeAndFill_mem_originalSignedBand_1021 H hi hc ν ρ hνH hρH μ p hp d hd hDensity hρ
  refine ⟨π, hπ, hπMap, hπBand, ?_⟩
  have hNorm : μ.restrict (finitePositiveDensityLocus d) ≤ (π.restrict C).map p := by
    rw [hπCore]
    exact normalizeAndFill_originalEvent_restrict_map_1021 ν ρ μ p hp d hd hDensity hνC
  let D := {z | 0 < d z}
  have hDAE : finitePositiveDensityLocus d =ᵐ[μ] D :=
    finitePositiveDensityLocus_rnDeriv_ae_1021 (ν.map p) μ
  have hD : MeasurableSet D := measurableSet_lt measurable_const hd
  have hInd : D.indicator d = d := by
    funext z
    by_cases hz : z ∈ D
    · exact Set.indicator_of_mem hz _
    · rw [Set.indicator_of_notMem hz]
      change ¬ 0 < d z at hz
      exact (le_antisymm (le_of_not_gt hz) zero_le).symm
  have hRes : ν.map p = (μ.restrict D).withDensity d := by
    rw [← withDensity_indicator hD, hInd]
    exact hDensity
  have hAC : ν.map p ≪ μ.restrict (finitePositiveDensityLocus d) := by
    rw [Measure.restrict_congr_set hDAE, hRes]
    exact withDensity_absolutelyContinuous _ _
  exact hAC.trans (Measure.absolutelyContinuous_of_le hNorm)

/-- Both sides test exactly the same null covers of the same original
cell. The left laws are precisely the positive part of H with pushforward
μ. The right witnesses are the sublaws used in the printed (sp:lift)
formula. Since a density is zero off its positive carrier, this gives
equality of their essential-union representatives in the μ measure
algebra, with no choice of representatives and no added feasibility. -/
theorem originalFixedMarginalCell_nullCover_iff_positiveBand_1021
    (H : Submodule ℝ (SignedMeasure W)) (hi : PositiveIdealPart1021 H)
    (hc : SignedTVClosed1021 H)
    (μ : Measure Z) [IsFiniteMeasure μ] (p : W → Z) (hp : Measurable p)
    (ρ : Measure W) [IsFiniteMeasure ρ] (hρH : ρ.toSignedMeasure ∈ H)
    (hρ : ρ.map p = μ) {C : Set W} (hC : MeasurableSet C) (A : Set Z) :
    (∀ (π : Measure W) [IsFiniteMeasure π], π.map p = μ →
      π.toSignedMeasure ∈ H → (π.restrict C).map p Aᶜ = 0) ↔
    (∀ (ν : Measure W) [IsFiniteMeasure ν], ν.map p ≪ μ →
      ν.toSignedMeasure ∈ H → (∀ᵐ x ∂ν, x ∈ C) → ν.map p Aᶜ = 0) := by
  constructor
  · intro hLifts ν _ hν hνH hνC
    obtain ⟨π, hπ, hπMap, hπBand, hπAC⟩ :=
      originalPositiveCell_has_sameBand_fixedMarginalLift_1021 H hi hc μ p hp
        ρ ν hρH hρ hνH hν hνC
    let _ : IsFiniteMeasure π := hπ
    exact hπAC (hLifts π hπMap hπBand)
  · intro hWitnesses π _ hπMap hπH
    have hLe : (π.restrict C).map p ≤ μ := by
      rw [← hπMap]
      exact Measure.map_mono Measure.restrict_le_self hp
    have hMem : (π.restrict C).toSignedMeasure ∈ H :=
      hi _ _ (Measure.zero_le_toSignedMeasure _)
        ((Measure.toSignedMeasure_le_toSignedMeasure_iff _ _).mpr Measure.restrict_le_self) hπH
    exact hWitnesses (π.restrict C) (Measure.absolutelyContinuous_of_le hLe) hMem
      (ae_restrict_mem hC)

/-- This is the exact measure-algebra support predicate used by the
printed finite Boolean-cell formula. No Borel selection is hidden here. -/
theorem rnPositiveCarrier_ae_subsets_iff_null_map_1021
    (κ μ : Measure Z) [IsFiniteMeasure κ] [IsFiniteMeasure μ]
    (hκ : κ ≪ μ) (A : Set Z) :
    (∀ᵐ z ∂μ, 0 < κ.rnDeriv μ z → z ∈ A) ↔ κ Aᶜ = 0 := by
  have hEq : κ = μ.withDensity (κ.rnDeriv μ) :=
    (Measure.withDensity_rnDeriv_eq κ μ hκ).symm
  calc
    (∀ᵐ z ∂μ, 0 < κ.rnDeriv μ z → z ∈ A) ↔
        ∀ᵐ z ∂μ, κ.rnDeriv μ z ≠ 0 → z ∈ A := by
      simp only [pos_iff_ne_zero]
    _ ↔ ∀ᵐ z ∂μ.withDensity (κ.rnDeriv μ), z ∈ A :=
      (ae_withDensity_iff (μ := μ) (p := fun z => z ∈ A)
        (Measure.measurable_rnDeriv κ μ)).symm
    _ ↔ κ Aᶜ = 0 := by rw [← hEq]; exact mem_ae_iff

end

end InvariantsUniversality.InvariantChoice.Concentration1021
