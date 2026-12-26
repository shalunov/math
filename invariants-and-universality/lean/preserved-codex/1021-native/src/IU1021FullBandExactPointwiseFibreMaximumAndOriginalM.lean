module

public import IU1021FullBandOriginalBooleanCellProjectionAvailability
public import IU1021OriginalCompactListMRepresentativesAndRationalQuota

@[expose] public section
open Function Filter MeasureTheory Set Topology TopologicalSpace
open scoped BigOperators Classical ENNReal MeasureTheory Topology

namespace InvariantsUniversality.InvariantChoice.Concentration1021

noncomputable section

variable {Z Y : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y]

def originalFibreListScore_1021 {n : ℕ}
    (L : Fin n → Compacts (Z × Y)) (r : Fin n → ℚ) (z : Z) (y : Y) : ℝ :=
  ∑ i, if (z,y) ∈ (L i : Set (Z × Y)) then (r i : ℝ) else 0

omit [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y] in
theorem originalFibreListScore_eq_profile_1021 {n : ℕ}
    (L : Fin n → Compacts (Z × Y)) (r : Fin n → ℚ) (z : Z) (y : Y) :
    originalFibreListScore_1021 L r z y =
      originalListCellScore_1021 r (originalListCellProfile_1021 (fun i => (L i : Set (Z × Y))) (z,y)) := by
  rw [originalFibreListScore_1021,originalListCellScore_1021,originalListCellProfile_1021,
    Finset.sum_filter]

omit [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- In the full band the printed pointwise integrand is the actual
attained maximum over the original fibre Y. No selection is made from
an enclosing graph. -/
theorem fullBand_originalPointwiseFibreMax_1021
    {n : ℕ} (L : Fin n → Compacts (Z × Y))
    (r : Fin n → ℚ) (hr : ∀ i, 0 ≤ r i) (z : Z) :
    IsGreatest (Set.range (originalFibreListScore_1021 L r z))
      (originalFiniteAvailabilityMax_1021
        (fun J => Prod.fst '' originalListBooleanCell_1021 (fun i => (L i : Set (Z × Y))) J)
        (originalListCellScore_1021 r) z) := by
  let c := originalListCellScore_1021 r
  let L' (i : Fin n) := (L i : Set (Z × Y))
  let C := originalListBooleanCell_1021 L'
  let A (J : Finset (Fin n)) := Prod.fst '' C J
  have hRange : (Set.range (originalFibreListScore_1021 L r z)) = c '' {J | z ∈ A J} := by
    ext v
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨originalListCellProfile_1021 L' (z,y),⟨(z,y),rfl,rfl⟩,
        (originalFibreListScore_eq_profile_1021 L r z y).symm⟩
    · rintro ⟨J,hA,rfl⟩
      obtain ⟨⟨x,y⟩,hJ,hxz⟩ := hA
      change x = z at hxz
      subst x
      have hP : originalListCellProfile_1021 L' (z,y) = J := hJ
      exact ⟨y,(originalFibreListScore_eq_profile_1021 L r z y).trans (congrArg c hP)⟩
  let y₀ := Classical.choice (inferInstance : Nonempty Y)
  have hAvailable : z ∈ ⋃ J, A J :=
    mem_iUnion.mpr ⟨originalListCellProfile_1021 L' (z,y₀),⟨(z,y₀),rfl,rfl⟩⟩
  let e := Fintype.equivFin (Finset (Fin n))
  let _ : LinearOrder (Finset (Fin n)) := LinearOrder.lift' e e.injective
  have hWin : z ∈ ⋃ J, originalMaximizingBaseCell1021 A c J := by
    rwa [iUnion_originalMaximizingBaseCell_1021]
  obtain ⟨J,hJ⟩ := mem_iUnion.mp hWin
  obtain ⟨hJA,hJMax⟩ := (mem_originalMaximizingBaseCell_iff_1021 A c J z).mp hJ
  have hG : IsGreatest (c '' {K | z ∈ A K}) (c J) := by
    refine ⟨⟨J,hJA,rfl⟩,?_⟩
    rintro _ ⟨K,hK,rfl⟩
    exact (hJMax K hK).1
  have hG' : IsGreatest (insert 0 (c '' {K | z ∈ A K})) (c J) := by
    refine ⟨Or.inr hG.1,?_⟩
    rintro _ (rfl|h)
    · exact Finset.sum_nonneg fun i _ => Rat.cast_nonneg.mpr (hr i)
    · exact hG.2 h
  change IsGreatest (Set.range (originalFibreListScore_1021 L r z))
    (sSup (insert 0 (c '' {K | z ∈ A K})))
  rw [hRange,hG'.csSup_eq]
  exact hG

/-- The exact full-band clause: integral of the actual maximum over
Y of the original finite indicator sum, with all weights unchanged. -/
theorem fullBand_originalCompactListM_eq_integral_actualFibreMax_1021
    (μ : Measure Z) [IsProbabilityMeasure μ]
    (hi : PositiveIdealPart1021 (⊤ : Submodule ℝ (SignedMeasure (Z × Y))))
    (hc : SignedTVClosed1021 (⊤ : Submodule ℝ (SignedMeasure (Z × Y))))
    (hne : (originalSignedFixedMarginalFamily1021
      (⊤ : Submodule ℝ (SignedMeasure (Z × Y))) μ).Nonempty)
    {n : ℕ} (L : Fin n → Compacts (Z × Y)) (r : Fin n → ℚ) (hr : ∀ i, 0 ≤ r i) :
    originalCompactListM_1021 ⊤ hi hc μ hne L r =
      ∫ z, sSup (Set.range (originalFibreListScore_1021 L r z)) ∂μ := by
  let A (J : Finset (Fin n)) :=
    Prod.fst '' originalListBooleanCell_1021 (fun i => (L i : Set (Z × Y))) J
  calc
    originalCompactListM_1021 ⊤ hi hc μ hne L r =
        ∫ z, originalFiniteAvailabilityMax_1021 A (originalListCellScore_1021 r) z ∂μ :=
      originalCompactListM_eq_any_representatives_1021 ⊤ hi hc μ hne L r hr A
        (fullBand_originalCompactListCell_projectedAvailability_1021 μ L)
    _ = ∫ z, sSup (Set.range (originalFibreListScore_1021 L r z)) ∂μ :=
      integral_congr_ae (ae_of_all _ fun z => (fullBand_originalPointwiseFibreMax_1021 L r hr z).csSup_eq.symm)

end

end InvariantsUniversality.InvariantChoice.Concentration1021
