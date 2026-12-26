module

public import IU1021OriginalSignedBandActualRNCellAvailability

@[expose] public section
open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology

namespace InvariantsUniversality.InvariantChoice.Concentration1021

noncomputable section

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- Realize exactly the specified base cut using only the original
cell witness. The cut may lie in an arbitrary equivalent carrier
representative; only the actual almost-everywhere containment is used. -/
theorem originalPositiveCell_normalizedRestrictionOnCut_1021
    (H : Submodule ℝ (SignedMeasure W)) (hi : PositiveIdealPart1021 H)
    (hc : SignedTVClosed1021 H)
    (μ : Measure Z) [IsFiniteMeasure μ] (p : W → Z) (hp : Measurable p)
    (ν : Measure W) [IsFiniteMeasure ν] (hνH : ν.toSignedMeasure ∈ H)
    (hνAC : ν.map p ≪ μ) {C : Set W} (hνC : ∀ᵐ x ∂ν, x ∈ C)
    {B : Set Z} (hB : MeasurableSet B)
    (hBIn : ∀ᵐ z ∂μ, z ∈ B → 0 < (ν.map p).rnDeriv μ z) :
    ∃ θ : Measure W, ∃ hθ : IsFiniteMeasure θ,
      @Measure.toSignedMeasure W _ θ hθ ∈ H ∧
      θ.map p = μ.restrict B ∧ (∀ᵐ x ∂θ, x ∈ C) := by
  let _ : IsFiniteMeasure (ν.map p) := Measure.isFiniteMeasure_map ν p
  let d := (ν.map p).rnDeriv μ
  let D := finitePositiveDensityLocus d
  let a := finitePositiveDensityReciprocal d ∘ p
  let τ := ν.withDensity a
  let θ := τ.restrict (p ⁻¹' B)
  have hd : Measurable d := Measure.measurable_rnDeriv _ _
  have hD : ν.map p = μ.withDensity d := (Measure.withDensity_rnDeriv_eq _ _ hνAC).symm
  have hτMap : τ.map p = μ.restrict D := normalizedSupportMeasure_map_1021 ν μ p hp d hd hD
  let _ : IsFiniteMeasure (τ.map p) := by rw [hτMap]; infer_instance
  let _ : IsFiniteMeasure τ := Measure.isFiniteMeasure_of_map hp.aemeasurable
  have hτH : τ.toSignedMeasure ∈ H :=
    finiteDensity_mem_signedBand_1021 H hi hc ν hνH a
      ((finitePositiveDensityReciprocal_measurable d hd).comp hp)
      (fun x => finitePositiveDensityReciprocal_ne_top d (p x))
  have hθH : θ.toSignedMeasure ∈ H :=
    hi _ _ (Measure.zero_le_toSignedMeasure θ)
      ((Measure.toSignedMeasure_le_toSignedMeasure_iff _ _).mpr Measure.restrict_le_self) hτH
  have hBD : B ∩ D =ᵐ[μ] B := by
    filter_upwards [hBIn, Measure.rnDeriv_ne_top (ν.map p) μ] with z hz hzFin
    change (z ∈ B ∧ (d z ≠ 0 ∧ d z ≠ ∞)) = (z ∈ B)
    exact propext ⟨fun h => h.1, fun h => ⟨h,ne_of_gt (hz h),hzFin⟩⟩
  have hθMap : θ.map p = μ.restrict B := by
    change (τ.restrict (p ⁻¹' B)).map p = μ.restrict B
    rw [← Measure.restrict_map hp hB,hτMap,Measure.restrict_restrict hB]
    exact Measure.restrict_congr_set hBD
  have hCarry : ∀ᵐ x ∂θ, x ∈ C := by
    have hτ : τ ≪ ν := withDensity_absolutelyContinuous ν a
    have hθ : θ ≪ τ := Measure.absolutelyContinuous_restrict
    exact (hθ.trans hτ).ae_le hνC
  exact ⟨θ,inferInstance,hθH,hθMap,hCarry⟩

end

end InvariantsUniversality.InvariantChoice.Concentration1021
