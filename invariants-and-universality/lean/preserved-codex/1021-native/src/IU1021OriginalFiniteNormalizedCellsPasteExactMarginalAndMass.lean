module

public import IU1021OriginalPositiveCellNormalizedRestrictionOnActualBaseCut

@[expose] public section
open Function Filter MeasureTheory Set
open scoped BigOperators ENNReal MeasureTheory Topology

namespace InvariantsUniversality.InvariantChoice.Concentration1021

noncomputable section

variable {Z W I : Type*} [MeasurableSpace Z] [MeasurableSpace W] [Fintype I]

/-- Paste the actual normalized cell laws on the selected disjoint
conull base cuts. The resulting law remains in the same signed band
and has each original cell mass equal to its selected base-cut mass. -/
theorem originalFiniteCellLaws_paste_exactMarginal_and_cells_1021
    (H : Submodule ℝ (SignedMeasure W)) (μ : Measure Z) [IsFiniteMeasure μ]
    (p : W → Z) (hp : Measurable p)
    (C : I → Set W) (hC : ∀ i, MeasurableSet (C i)) (hCdis : Pairwise (Disjoint on C))
    (B : I → Set Z) (hB : ∀ i, MeasurableSet (B i)) (hBdis : Pairwise (Disjoint on B))
    (hBmax : ∀ᵐ z ∂μ, z ∈ ⋃ i, B i)
    (θ : I → Measure W) (hFin : ∀ i, IsFiniteMeasure (θ i))
    (hH : ∀ i, @Measure.toSignedMeasure W _ (θ i) (hFin i) ∈ H)
    (hMap : ∀ i, (θ i).map p = μ.restrict (B i))
    (hCarry : ∀ i, ∀ᵐ x ∂θ i, x ∈ C i) :
    ∃ π : Measure W, ∃ hπ : IsFiniteMeasure π,
      @Measure.toSignedMeasure W _ π hπ ∈ H ∧ π.map p = μ ∧
        ∀ i, π (C i) = μ (B i) := by
  classical
  let π := Measure.sum θ
  have hπMap : π.map p = μ := by
    calc
      π.map p = Measure.sum (fun i => (θ i).map p) := Measure.map_sum hp.aemeasurable
      _ = Measure.sum (fun i => μ.restrict (B i)) := congrArg Measure.sum (funext hMap)
      _ = μ.restrict (⋃ i, B i) := (Measure.restrict_iUnion hBdis hB).symm
      _ = μ := Measure.restrict_eq_self_of_ae_mem hBmax
  let _ : IsFiniteMeasure (π.map p) := by rw [hπMap]; infer_instance
  let _ : IsFiniteMeasure π := Measure.isFiniteMeasure_of_map hp.aemeasurable
  let S (i : I) := @Measure.toSignedMeasure W _ (θ i) (hFin i)
  have hSignedSum : π.toSignedMeasure = ∑ i, S i := by
    ext1 A hA
    have hCell (i : I) : S i A = (θ i A).toReal := by
      let _ : IsFiniteMeasure (θ i) := hFin i
      exact Measure.toSignedMeasure_apply_measurable hA
    rw [Measure.toSignedMeasure_apply_measurable hA,measureReal_def]
    change (Measure.sum θ A).toReal = _
    rw [Measure.sum_apply _ hA,tsum_fintype,ENNReal.toReal_sum]
    · simp only [FunLike.coe_sum,Finset.sum_apply,hCell]
    · intro i _
      let _ : IsFiniteMeasure (θ i) := hFin i
      exact measure_ne_top _ _
  have hπH : π.toSignedMeasure ∈ H := by
    rw [hSignedSum]
    exact H.sum_mem fun i _ => hH i
  refine ⟨π,inferInstance,hπH,hπMap,fun i => ?_⟩
  have hOff (j : I) (hji : j ≠ i) : θ j (C i) = 0 := by
    apply measure_mono_null _ (mem_ae_iff.mp (hCarry j))
    intro x hxi hxj
    exact (Set.disjoint_left.mp (hCdis hji)) hxj hxi
  calc
    π (C i) = ∑' j, θ j (C i) := Measure.sum_apply _ (hC i)
    _ = θ i (C i) := tsum_eq_single i hOff
    _ = ((θ i).restrict (C i)) univ := (Measure.restrict_apply_univ _).symm
    _ = θ i univ := congrArg (fun m : Measure W => m univ)
      (Measure.restrict_eq_self_of_ae_mem (hCarry i))
    _ = ((θ i).map p) univ := by rw [Measure.map_apply hp MeasurableSet.univ,preimage_univ]
    _ = μ (B i) := by rw [hMap,Measure.restrict_apply_univ]

end

end InvariantsUniversality.InvariantChoice.Concentration1021
