module

public import IU1021ActualSupportNormalization
public import Mathlib.MeasureTheory.VectorMeasure.Order
public import Mathlib.MeasureTheory.VectorMeasure.TotalVariation
public import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
public import Mathlib.MeasureTheory.Measure.Continuity

@[expose] public section
open Filter MeasureTheory Set
open scoped ENNReal NNReal MeasureTheory Topology

namespace InvariantsUniversality.InvariantChoice.Concentration1021

noncomputable section

variable {W Z : Type*} [MeasurableSpace W] [MeasurableSpace Z]

/-- Positive order-ideal projection of a literal signed linear band. The
receiver supplies this from its signed solidity, not from measurability
or monotone limits on the positive cone. -/
def PositiveIdealPart1021 (H : Submodule ℝ (SignedMeasure W)) : Prop :=
  ∀ s t : SignedMeasure W, 0 ≤ s → s ≤ t → t ∈ H → s ∈ H

/-- Sequential closure in the actual signed total-variation norm,
expressed via the real value of Mathlib's extended variation distance. -/
def SignedTVClosed1021 (H : Submodule ℝ (SignedMeasure W)) : Prop :=
  ∀ (s : ℕ → SignedMeasure W) (t : SignedMeasure W), (∀ n, s n ∈ H) →
    Tendsto (fun n => (VectorMeasure.etvDist t (s n)).toReal) atTop (𝓝 0) →
    t ∈ H

theorem finiteDensity_mem_signedBand_1021
    (H : Submodule ℝ (SignedMeasure W))
    (hi : PositiveIdealPart1021 H) (hc : SignedTVClosed1021 H)
    (ν : Measure W) [IsFiniteMeasure ν] (hν : ν.toSignedMeasure ∈ H)
    (a : W → ℝ≥0∞) (ha : Measurable a) (haFin : ∀ x, a x ≠ ∞)
    [IsFiniteMeasure (ν.withDensity a)] :
    (ν.withDensity a).toSignedMeasure ∈ H := by
  let κ := ν.withDensity a
  let A (n : ℕ) : Set W := {x | a x ≤ (((n : ℕ) : ℝ≥0) : ℝ≥0∞)}
  have hA (n : ℕ) : MeasurableSet (A n) :=
    measurableSet_le ha measurable_const
  have hAmono : Monotone A := by
    intro i j hij x hx
    have hij' : (i : ℝ≥0) ≤ (j : ℝ≥0) := Nat.cast_le.mpr hij
    exact hx.trans (ENNReal.coe_le_coe.mpr hij')
  have hInter : (⋂ n, (A n)ᶜ) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_gt (a x).toNNReal
    have hxn : x ∈ A n := by
      change a x ≤ (((n : ℕ) : ℝ≥0) : ℝ≥0∞)
      calc
        a x = (↑(a x).toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal (haFin x)).symm
        _ ≤ _ := ENNReal.coe_le_coe.mpr hn.le
    exact (Set.mem_iInter.mp hx n) hxn
  have hDominated (n : ℕ) : κ.restrict (A n) ≤ (n : ℝ≥0) • ν := by
    change (ν.withDensity a).restrict (A n) ≤ (n : ℝ≥0) • ν
    rw [restrict_withDensity (hA n), ← withDensity_indicator (hA n), ← Measure.coe_nnreal_smul,
      ← withDensity_const]
    apply withDensity_mono
    exact ae_of_all _ fun x => by
      by_cases hx : x ∈ A n
      · rw [Set.indicator_of_mem hx]
        exact hx
      · rw [Set.indicator_of_notMem hx]
        exact zero_le
  let s (n : ℕ) : SignedMeasure W := (κ.restrict (A n)).toSignedMeasure
  have hs (n : ℕ) : s n ∈ H := by
    apply hi (s n) (((n : ℝ≥0) • ν).toSignedMeasure)
    · exact Measure.zero_le_toSignedMeasure _
    · exact (Measure.toSignedMeasure_le_toSignedMeasure_iff _ _).mpr (hDominated n)
    · rw [Measure.toSignedMeasure_smul, NNReal.smul_def]
      exact H.smul_mem ((n : ℝ≥0) : ℝ) hν
  have hDiff (n : ℕ) :
      κ.toSignedMeasure - s n = (κ.restrict (A n)ᶜ).toSignedMeasure := by
    have hSum :
        s n + (κ.restrict (A n)ᶜ).toSignedMeasure = κ.toSignedMeasure := by
      change (κ.restrict (A n)).toSignedMeasure +
          (κ.restrict (A n)ᶜ).toSignedMeasure = κ.toSignedMeasure
      rw [← Measure.toSignedMeasure_add]
      exact Measure.toSignedMeasure_congr (Measure.restrict_add_restrict_compl (hA n))
    calc
      κ.toSignedMeasure - s n =
          (s n + (κ.restrict (A n)ᶜ).toSignedMeasure) - s n := by rw [hSum]
      _ = (κ.restrict (A n)ᶜ).toSignedMeasure := by rw [add_sub_cancel_left]
  have hTV (n : ℕ) : VectorMeasure.etvDist κ.toSignedMeasure (s n) = κ (A n)ᶜ := by
    rw [VectorMeasure.etvDist, hDiff, Measure.variation_toSignedMeasure,
      Measure.restrict_apply_univ]
  have hTail : Tendsto (fun n => κ (A n)ᶜ) atTop (𝓝 0) := by
    have hAnti : Antitone (fun n => (A n)ᶜ) := fun _ _ hij => Set.compl_subset_compl.mpr (hAmono hij)
    have h := tendsto_measure_iInter_atTop (μ := κ)
      (s := fun n => (A n)ᶜ) (fun n => (hA n).compl.nullMeasurableSet)
      hAnti ⟨0, measure_ne_top κ _⟩
    change Tendsto (fun n => κ (A n)ᶜ) atTop (𝓝 (κ (⋂ n, (A n)ᶜ))) at h
    rwa [hInter, measure_empty] at h
  refine hc s κ.toSignedMeasure hs ?_
  have h := (ENNReal.continuousAt_toReal (x := 0) (by simp)).tendsto.comp hTail
  change Tendsto (fun n => (κ (A n)ᶜ).toReal) atTop (𝓝 (ENNReal.toReal 0)) at h
  simpa only [ENNReal.toReal_zero, hTV] using h

/-- Both constructed positive pieces lie in the same signed band. The
output measure is finite because its exact first marginal is finite. -/
theorem normalizeAndFill_mem_originalSignedBand_1021
    (H : Submodule ℝ (SignedMeasure W))
    (hi : PositiveIdealPart1021 H) (hc : SignedTVClosed1021 H)
    (ν ρ : Measure W) [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    (hν : ν.toSignedMeasure ∈ H) (hρH : ρ.toSignedMeasure ∈ H)
    (μ : Measure Z) [IsFiniteMeasure μ] (p : W → Z) (hp : Measurable p)
    (d : Z → ℝ≥0∞) (hd : Measurable d) (hDensity : ν.map p = μ.withDensity d)
    (hρ : ρ.map p = μ) :
    ∃ π : Measure W, ∃ hfin : IsFiniteMeasure π,
      π = ν.withDensity (finitePositiveDensityReciprocal d ∘ p) +
        ρ.restrict (p ⁻¹' (finitePositiveDensityLocus d)ᶜ) ∧
      π.map p = μ ∧ @Measure.toSignedMeasure W _ π hfin ∈ H := by
  let τ := ν.withDensity (finitePositiveDensityReciprocal d ∘ p)
  let B := p ⁻¹' (finitePositiveDensityLocus d)ᶜ
  have hτmap : τ.map p = μ.restrict (finitePositiveDensityLocus d) :=
    normalizedSupportMeasure_map_1021 ν μ p hp d hd hDensity
  let _ : IsFiniteMeasure (τ.map p) := by
    rw [hτmap]
    infer_instance
  let _ : IsFiniteMeasure τ := Measure.isFiniteMeasure_of_map hp.aemeasurable
  refine ⟨τ + ρ.restrict B, inferInstance, rfl,
    normalizeAndFill_originalMarginal_1021 ν ρ μ p hp d hd hDensity hρ, ?_⟩
  rw [Measure.toSignedMeasure_add]
  apply H.add_mem
  · exact finiteDensity_mem_signedBand_1021 H hi hc ν hν _
      ((finitePositiveDensityReciprocal_measurable d hd).comp hp)
      (fun x => finitePositiveDensityReciprocal_ne_top d (p x))
  · apply hi _ ρ.toSignedMeasure (Measure.zero_le_toSignedMeasure _) _ hρH
    exact (Measure.toSignedMeasure_le_toSignedMeasure_iff _ _).mpr Measure.restrict_le_self

end

end InvariantsUniversality.InvariantChoice.Concentration1021
