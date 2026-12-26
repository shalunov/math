module

public import IU1021OriginalAvailabilityRealizeFiniteMaximizingCellLaw
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section
open Function Filter MeasureTheory Set
open scoped BigOperators ENNReal MeasureTheory Topology

namespace InvariantsUniversality.InvariantChoice.Concentration1021

noncomputable section

variable {Z Y I : Type*} [MeasurableSpace Z] [MeasurableSpace Y] [Fintype I] [LinearOrder I]

/-- Exact support value in its finite base-piece form. The lower witness
is an actual law in F, and the upper inequality is established for each
competing original law by reading the same joint partition. -/
theorem originalAvailability_actualFiniteCellSupport_1021
    (H : Submodule ℝ (SignedMeasure (Z × Y))) (hi : PositiveIdealPart1021 H)
    (hc : SignedTVClosed1021 H) (μ : Measure Z) [IsProbabilityMeasure μ]
    (hne : (originalSignedFixedMarginalFamily1021 H μ).Nonempty)
    (C : I → Set (Z × Y)) (hC : ∀ i, MeasurableSet (C i))
    (hCdis : Pairwise (Disjoint on C)) (hCcover : (⋃ i, C i) = univ)
    (A : I → Set Z) (hA : ∀ i, originalCellAvailability_1021 H μ (C i) (A i))
    (c : I → ℝ) :
    (∃ π ∈ originalSignedFixedMarginalFamily1021 H μ,
      (∑ i, c i * π.real (C i)) = ∑ i, c i * μ.real (originalMaximizingBaseCell1021 A c i)) ∧
    (∀ π ∈ originalSignedFixedMarginalFamily1021 H μ,
      (∑ i, c i * π.real (C i)) ≤ ∑ i, c i * μ.real (originalMaximizingBaseCell1021 A c i)) := by
  classical
  let B := originalMaximizingBaseCell1021 A c
  let U := ⋃ i, B i
  let L (j : I) : Set (Z × Y) := Prod.fst ⁻¹' B j
  have hBm (j : I) : MeasurableSet (B j) :=
    originalMaximizingBaseCell_measurable_1021 A (fun i => (hA i).1) c j
  have hBdis : Pairwise (Disjoint on B) := fun i j hij =>
    (originalMaximizingBaseCell_pairwise_1021 A c).disjoint_of_ne (mem_univ i) (mem_univ j) hij
  have hLm (j : I) : MeasurableSet (L j) := measurable_fst (hBm j)
  obtain ⟨π₀,hπ₀,hπ₀Cells⟩ :=
    originalCellAvailability_realizeMaximizingCells_1021 H hi hc μ hne C hC hCdis hCcover A hA c
  refine ⟨⟨π₀,hπ₀,?_⟩,?_⟩
  · apply Finset.sum_congr rfl
    intro i _
    rw [measureReal_def,measureReal_def,hπ₀Cells]
  · intro π hπ
    obtain ⟨hπFin,_⟩ := hπ.2
    let _ : IsFiniteMeasure π := hπFin
    have hFull : μ U = μ univ := by
      calc
        μ U = ∑' j, μ (B j) := measure_iUnion hBdis hBm
        _ = ∑' j, π₀ (C j) := tsum_congr (fun j => (hπ₀Cells j).symm)
        _ = π₀ (⋃ j, C j) := (measure_iUnion hCdis hC).symm
        _ = μ univ := by rw [hCcover,← Measure.fst_univ,hπ₀.1]
    have hUa : U ∈ ae μ := by
      apply mem_ae_iff.mpr
      rw [measure_compl (MeasurableSet.iUnion hBm) (measure_ne_top μ _), hFull,tsub_self]
    have hUπ : ∀ᵐ x ∂π, x ∈ ⋃ j, L j := by
      have h : U ∈ ae (π.map Prod.fst) := by
        rw [show π.map Prod.fst = μ from hπ.1]
        exact hUa
      have h' := mem_ae_of_mem_ae_map (μ := π) measurable_fst.aemeasurable h
      apply Filter.eventually_mem_set.mpr
      simpa only [U,L,preimage_iUnion] using h'
    have hRow (i : I) : π.real (C i) = ∑ j, π.real (C i ∩ L j) := by
      have hd : Pairwise (Disjoint on (fun j => C i ∩ L j)) := by
        intro j k hjk
        exact Set.disjoint_left.mpr fun x hx hy =>
          Set.disjoint_left.mp (hBdis hjk)
            (show x.1 ∈ B j from hx.2) (show x.1 ∈ B k from hy.2)
      calc
        π.real (C i) = π.real (⋃ j, C i ∩ L j) := by
          apply measureReal_congr
          rw [← inter_iUnion]
          filter_upwards [hUπ] with x hx
          exact propext ⟨fun h => ⟨h,hx⟩,fun h => h.1⟩
        _ = ∑ j, π.real (C i ∩ L j) :=
          measureReal_iUnion_fintype hd (fun j => (hC i).inter (hLm j))
    have hCol (j : I) : (∑ i, π.real (C i ∩ L j)) = μ.real (B j) := by
      have hd : Pairwise (Disjoint on (fun i => C i ∩ L j)) := by
        intro i k hik
        exact Set.disjoint_left.mpr fun x hx hy =>
          Set.disjoint_left.mp (hCdis hik) hx.1 hy.1
      calc
        (∑ i, π.real (C i ∩ L j)) = π.real (⋃ i, C i ∩ L j) :=
          (measureReal_iUnion_fintype hd (fun i => (hC i).inter (hLm j))).symm
        _ = π.real (L j) := by rw [← iUnion_inter,hCcover,univ_inter]
        _ = μ.real (B j) := by
          change (π (Prod.fst ⁻¹' B j)).toReal = (μ (B j)).toReal
          rw [← Measure.map_apply measurable_fst (hBm j),show π.map Prod.fst = μ from hπ.1]
    have hOff (i j : I) (hlt : c j < c i) : π.real (C i ∩ L j) = 0 := by
      have hNull : (π.restrict (C i)).fst (A i)ᶜ = 0 := by
        apply ((hA i).2 (A i)).mp _ π hπ
        simp only [Set.sdiff_self,measure_empty]
      rw [Measure.fst_apply (hA i).1.compl,Measure.restrict_apply (measurable_fst (hA i).1.compl)]
        at hNull
      have hz : π (C i ∩ L j) = 0 := by
        apply measure_mono_null _ hNull
        intro x hx
        refine ⟨?_,hx.1⟩
        intro hxi
        have hxj : x.1 ∈ originalMaximizingBaseCell1021 A c j := hx.2
        exact (not_lt_of_ge
          (((mem_originalMaximizingBaseCell_iff_1021 A c j x.1).mp hxj).2 i hxi).1) hlt
      simp only [measureReal_def,hz,ENNReal.toReal_zero]
    calc
      (∑ i, c i * π.real (C i)) = ∑ i, ∑ j, c i * π.real (C i ∩ L j) := by
        simp only [hRow,Finset.mul_sum]
      _ = ∑ j, ∑ i, c i * π.real (C i ∩ L j) := Finset.sum_comm
      _ ≤ ∑ j, ∑ i, c j * π.real (C i ∩ L j) := by
        apply Finset.sum_le_sum
        intro j _
        apply Finset.sum_le_sum
        intro i _
        by_cases hij : c i ≤ c j
        · exact mul_le_mul_of_nonneg_right hij measureReal_nonneg
        · simp only [hOff i j (lt_of_not_ge hij),mul_zero,le_refl]
      _ = ∑ j, c j * μ.real (B j) := by simp only [← Finset.mul_sum,hCol]

end

end InvariantsUniversality.InvariantChoice.Concentration1021
