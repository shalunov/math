module

public import IU1021OriginalFixedMarginalCellEssentialCarrierAttainment
public import IU1021OriginalFiniteMaximizingBorelBaseCellPartition
public import IU1021OriginalFiniteNormalizedCellsPasteExactMarginalAndMass

@[expose] public section
open Function Filter MeasureTheory Set
open scoped BigOperators ENNReal MeasureTheory Topology

namespace InvariantsUniversality.InvariantChoice.Concentration1021

noncomputable section

variable {Z Y I : Type*} [MeasurableSpace Z] [MeasurableSpace Y] [Fintype I] [LinearOrder I]

/-- A Borel representative of the literal essential union in the fixed
base measure algebra: its null covers are exactly the common null
covers of the original band's C-restricted first marginals. -/
def originalCellAvailability_1021
    (H : Submodule ℝ (SignedMeasure (Z × Y))) (μ : Measure Z)
    (C : Set (Z × Y)) (A : Set Z) : Prop :=
  MeasurableSet A ∧ ∀ V : Set Z, μ (A \ V) = 0 ↔
    ∀ π ∈ originalSignedFixedMarginalFamily1021 H μ, (π.restrict C).fst Vᶜ = 0

/-- The exact pointwise winning labels give a single maximizer candidate
on the original law space, with the stated mass on every original cell.
No particular representative of availability is prescribed. -/
theorem originalCellAvailability_realizeMaximizingCells_1021
    (H : Submodule ℝ (SignedMeasure (Z × Y))) (hi : PositiveIdealPart1021 H)
    (hc : SignedTVClosed1021 H) (μ : Measure Z) [IsProbabilityMeasure μ]
    (hne : (originalSignedFixedMarginalFamily1021 H μ).Nonempty)
    (C : I → Set (Z × Y)) (hC : ∀ i, MeasurableSet (C i))
    (hCdis : Pairwise (Disjoint on C)) (hCcover : (⋃ i, C i) = univ)
    (A : I → Set Z) (hA : ∀ i, originalCellAvailability_1021 H μ (C i) (A i))
    (c : I → ℝ) :
    ∃ π ∈ originalSignedFixedMarginalFamily1021 H μ,
      ∀ i, π (C i) = μ (originalMaximizingBaseCell1021 A c i) := by
  classical
  let B := originalMaximizingBaseCell1021 A c
  have hBm (i : I) : MeasurableSet (B i) :=
    originalMaximizingBaseCell_measurable_1021 A (fun j => (hA j).1) c i
  have hBdis : Pairwise (Disjoint on B) := fun i j hij =>
    (originalMaximizingBaseCell_pairwise_1021 A c).disjoint_of_ne (mem_univ i) (mem_univ j) hij
  have hCover : ∀ᵐ z ∂μ, z ∈ ⋃ i, B i := by
    have hU : (⋃ i, B i) = ⋃ i, A i := iUnion_originalMaximizingBaseCell_1021 A c
    rw [hU]
    apply mem_ae_iff.mpr
    let U := ⋃ i, A i
    have hUm : MeasurableSet U := MeasurableSet.iUnion (fun i => (hA i).1)
    obtain ⟨ρ,hρ⟩ := hne
    have hNull (i : I) : (ρ.restrict (C i)).fst Uᶜ = 0 := by
      apply ((hA i).2 U).mp _ ρ hρ
      rw [sdiff_eq_empty.mpr (subset_iUnion A i),measure_empty]
    have hρSum : Measure.sum (fun i => (ρ.restrict (C i)).fst) = μ := by
      calc
        Measure.sum (fun i => (ρ.restrict (C i)).fst) =
            (Measure.sum (fun i => ρ.restrict (C i))).fst := (Measure.fst_sum _).symm
        _ = (ρ.restrict (⋃ i, C i)).fst :=
          congrArg Measure.fst (Measure.restrict_iUnion hCdis hC).symm
        _ = μ := by rw [hCcover,Measure.restrict_univ,hρ.1]
    change μ Uᶜ = 0
    rw [← hρSum,Measure.sum_apply _ hUm.compl]
    simp only [hNull,tsum_zero]
  have hPick (i : I) :
      ∃ θ : Measure (Z × Y), ∃ hθ : IsFiniteMeasure θ,
        @Measure.toSignedMeasure (Z × Y) _ θ hθ ∈ H ∧
        θ.fst = μ.restrict (B i) ∧ (∀ᵐ x ∂θ, x ∈ C i) := by
    obtain ⟨T,hT,hCell⟩ := originalSignedFixedMarginal_cellCarrier_attained_1021 H hi hc μ hne (C i)
    obtain ⟨hTfin,hTH⟩ := hT.2
    let _ : IsFiniteMeasure T := hTfin
    let ν := T.restrict (C i)
    have hνH : ν.toSignedMeasure ∈ H :=
      hi _ _ (Measure.zero_le_toSignedMeasure _)
        ((Measure.toSignedMeasure_le_toSignedMeasure_iff _ _).mpr Measure.restrict_le_self) hTH
    have hν : ν.fst ≪ μ := by
      rw [← hT.1]
      exact Measure.absolutelyContinuous_restrict.map measurable_fst
    let _ : IsFiniteMeasure ν.fst := Measure.isFiniteMeasure_map ν Prod.fst
    let E := {z | 0 < ν.fst.rnDeriv μ z}
    have hνE : ν.fst Eᶜ = 0 :=
      (rnPositiveCarrier_ae_subsets_iff_null_map_1021 ν.fst μ hν E).mp (ae_of_all _ fun _ h => h)
    have hAE : μ (A i \ E) = 0 := ((hA i).2 E).mpr ((hCell E).mp hνE)
    have hBIn : ∀ᵐ z ∂μ, z ∈ B i → 0 < ν.fst.rnDeriv μ z := by
      rw [ae_iff]
      apply measure_mono_null _ hAE
      intro z hz
      have hf : z ∈ B i ∧ ¬ (0 < ν.fst.rnDeriv μ z) := not_imp.mp hz
      exact ⟨((mem_originalMaximizingBaseCell_iff_1021 A c i z).mp hf.1).1,hf.2⟩
    exact originalPositiveCell_normalizedRestrictionOnCut_1021 H hi hc μ Prod.fst measurable_fst
      ν hνH hν (ae_restrict_mem (hC i)) (hBm i) hBIn
  choose θ hθfin hθH hθMap hθCarry using hPick
  obtain ⟨π,hπ,hπH,hπMap,hπCells⟩ :=
    originalFiniteCellLaws_paste_exactMarginal_and_cells_1021 H μ Prod.fst measurable_fst
      C hC hCdis B hBm hBdis hCover θ hθfin hθH hθMap hθCarry
  exact ⟨π,⟨hπMap,⟨hπ,hπH⟩⟩,hπCells⟩

end

end InvariantsUniversality.InvariantChoice.Concentration1021
