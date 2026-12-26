module

public import IU1021OriginalFiniteMaximizingBorelBaseCellPartition
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section
open Filter MeasureTheory Set
open scoped BigOperators ENNReal MeasureTheory Topology

namespace InvariantsUniversality.InvariantChoice.Concentration1021

noncomputable section

variable {Z I : Type*} [MeasurableSpace Z] [Fintype I] [LinearOrder I]

/-- Literal maximum of the available cell scores, with value zero
where no label is available. The printed rational prices make all
cell scores nonnegative, so inserting zero does not alter a nonempty
pointwise maximum. -/
def originalFiniteAvailabilityMax_1021 (A : I → Set Z) (c : I → ℝ) (z : Z) : ℝ :=
  sSup (insert 0 (c '' {i | z ∈ A i}))

omit [MeasurableSpace Z] in
theorem originalFiniteAvailabilityMax_eq_winningIndicators_1021
    (A : I → Set Z) (c : I → ℝ) (hc : ∀ i, 0 ≤ c i) (z : Z) :
    originalFiniteAvailabilityMax_1021 A c z =
      ∑ i, (originalMaximizingBaseCell1021 A c i).indicator (fun _ => c i) z := by
  classical
  by_cases hz : z ∈ ⋃ i, A i
  · have hU : z ∈ ⋃ i, originalMaximizingBaseCell1021 A c i := by
      rwa [iUnion_originalMaximizingBaseCell_1021]
    obtain ⟨i,hi⟩ := mem_iUnion.mp hU
    obtain ⟨hiA,hiMax⟩ := (mem_originalMaximizingBaseCell_iff_1021 A c i z).mp hi
    have hG : IsGreatest (insert 0 (c '' {j | z ∈ A j})) (c i) := by
      refine ⟨Or.inr ⟨i,hiA,rfl⟩,?_⟩
      rintro _ (rfl|⟨j,hj,rfl⟩)
      · exact hc i
      · exact (hiMax j hj).1
    rw [originalFiniteAvailabilityMax_1021,hG.csSup_eq]
    symm
    rw [Finset.sum_eq_single i]
    · exact Set.indicator_of_mem hi _
    · intro j _ hji
      apply Set.indicator_of_notMem
      intro hj
      exact Set.disjoint_left.mp
        ((originalMaximizingBaseCell_pairwise_1021 A c).disjoint_of_ne
          (mem_univ j) (mem_univ i) hji) hj hi
    · intro hi'
      exact (hi' (Finset.mem_univ i)).elim
  · have hEmpty : {i | z ∈ A i} = (∅ : Set I) := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact hz (mem_iUnion.mpr ⟨i,hi⟩)
    have hNo (i : I) : z ∉ originalMaximizingBaseCell1021 A c i := by
      intro h
      exact hz (mem_iUnion.mpr ⟨i,((mem_originalMaximizingBaseCell_iff_1021 A c i z).mp h).1⟩)
    have hInd (i : I) :
        (originalMaximizingBaseCell1021 A c i).indicator (fun _ => c i) z = 0 :=
      Set.indicator_of_notMem (hNo i) _
    simp only [originalFiniteAvailabilityMax_1021,hEmpty,Set.image_empty,insert_empty_eq,csSup_singleton,
      hInd,Finset.sum_const_zero]

/-- Integrate the literal pointwise maximum on the fixed base. Each
term uses its actual maximizing Borel cut and the original base mass. -/
theorem originalFiniteAvailabilityMax_integral_eq_mass_1021
    (μ : Measure Z) [IsFiniteMeasure μ] (A : I → Set Z) (hA : ∀ i, MeasurableSet (A i))
    (c : I → ℝ) (hc : ∀ i, 0 ≤ c i) :
    (∫ z, originalFiniteAvailabilityMax_1021 A c z ∂μ) =
      ∑ i, c i * μ.real (originalMaximizingBaseCell1021 A c i) := by
  let B := originalMaximizingBaseCell1021 A c
  have hBm (i : I) : MeasurableSet (B i) := originalMaximizingBaseCell_measurable_1021 A hA c i
  calc
    (∫ z, originalFiniteAvailabilityMax_1021 A c z ∂μ) =
        ∫ z, ∑ i, (B i).indicator (fun _ => c i) z ∂μ :=
      integral_congr_ae (ae_of_all _ (originalFiniteAvailabilityMax_eq_winningIndicators_1021 A c hc))
    _ = ∑ i, ∫ z, (B i).indicator (fun _ => c i) z ∂μ :=
      integral_finsetSum _ (fun i _ => (integrable_const (c i)).indicator (hBm i))
    _ = ∑ i, c i * μ.real (B i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_indicator_const (c i) (hBm i),smul_eq_mul,mul_comm]

end

end InvariantsUniversality.InvariantChoice.Concentration1021
