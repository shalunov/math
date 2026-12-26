module

public import IU1021OriginalCompactListBooleanCellsAndLiteralM
public import IU1021CompactGraphAndCountableCompactUnionExactBorelSelection

@[expose] public section
open Function Filter MeasureTheory Set Topology TopologicalSpace
open scoped BigOperators ENNReal MeasureTheory Topology

namespace InvariantsUniversality.InvariantChoice.Concentration1021

noncomputable section

variable {W : Type*} [MetricSpace W] [CompactSpace W]

/-- Each actual finite Boolean cell is globally Kσ in the original
compact product: it is closed ∩ open, including the all-negative cell. -/
theorem originalCompactListBooleanCell_countableCompact_1021
    {n : ℕ} (L : Fin n → Compacts W) (J : Finset (Fin n)) :
    ∃ K : ℕ → Set W, (∀ n, IsCompact (K n)) ∧
      originalListBooleanCell_1021 (fun i => (L i : Set W)) J = ⋃ n, K n := by
  classical
  let F : Set W := ⋂ i, if i ∈ J then (L i : Set W) else univ
  let U : Set W := ⋂ i, if i ∈ J then univ else (L i : Set W)ᶜ
  have hF : IsClosed F := isClosed_iInter fun i => by
    by_cases hi : i ∈ J
    · simpa only [ite_eq_left hi] using (L i).isCompact.isClosed
    · simpa only [ite_eq_right hi] using (isClosed_univ : IsClosed (univ : Set W))
  have hU : IsOpen U := isOpen_iInter_of_finite fun i => by
    by_cases hi : i ∈ J
    · simpa only [ite_eq_left hi] using (isOpen_univ : IsOpen (univ : Set W))
    · simpa only [ite_eq_right hi] using (L i).isCompact.isClosed.isOpen_compl
  have hCell : originalListBooleanCell_1021 (fun i => (L i : Set W)) J = F ∩ U := by
    ext x
    rw [mem_originalListBooleanCell_iff_1021]
    constructor
    · intro h
      refine ⟨mem_iInter.mpr ?_,mem_iInter.mpr ?_⟩
      · intro i
        by_cases hi : i ∈ J
        · simpa only [ite_eq_left hi] using (h i).mp hi
        · rw [ite_eq_right hi]
          exact mem_univ _
      · intro i
        by_cases hi : i ∈ J
        · rw [ite_eq_left hi]
          exact mem_univ _
        · rw [ite_eq_right hi]
          exact fun hx => hi ((h i).mpr hx)
    · rintro ⟨hFx,hUx⟩ i
      by_cases hi : i ∈ J
      · have hx := mem_iInter.mp hFx i
        rw [ite_eq_left hi] at hx
        exact ⟨fun _ => hx,fun _ => hi⟩
      · have hx := mem_iInter.mp hUx i
        rw [ite_eq_right hi] at hx
        exact ⟨fun h' => (hi h').elim,fun h' => (hx h').elim⟩
  obtain ⟨V,hV,hEq⟩ := hU.isClosed_compl.isGδ.eq_iInter_nat
  have hUUnion : U = ⋃ n, (V n)ᶜ := by
    have hc := congrArg Set.compl hEq
    change (Uᶜ)ᶜ = (⋂ n, V n)ᶜ at hc
    rwa [compl_compl, compl_iInter] at hc
  refine ⟨fun n => F ∩ (V n)ᶜ,fun n => (hF.inter (hV n).isClosed_compl).isCompact,?_⟩
  rw [hCell,hUUnion,inter_iUnion]

variable {Z Y : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y]

/-- On a full band, the literal set image of a globally Kσ cell is an
availability representative. A genuine Borel section of the cell
supplies a full fixed-marginal graph law whose restriction has exactly
the projected-cell marginal. -/
theorem fullBand_countableCompactCell_projectedAvailability_1021
    (μ : Measure Z) [IsProbabilityMeasure μ]
    (C : ℕ → Set (Z × Y)) (hC : ∀ n, IsCompact (C n)) :
    originalCellAvailability_1021 (⊤ : Submodule ℝ (SignedMeasure (Z × Y))) μ
      (⋃ n, C n) (Prod.fst '' (⋃ n, C n)) := by
  classical
  let D := ⋃ n, C n
  let U := Prod.fst '' D
  have hD : MeasurableSet D := MeasurableSet.iUnion (fun n => (hC n).isClosed.measurableSet)
  obtain ⟨hU,s,hs,hSel⟩ := countableCompactGraphUnion_borelSelection_1021 C hC
  let g : Z → Z × Y := fun x => (x,s x)
  have hg : Measurable g := measurable_id.prodMk hs
  have hPre : g ⁻¹' D = U := by
    ext x
    exact ⟨fun hx => ⟨g x,hx,rfl⟩,fun hx => hSel x hx⟩
  let γ := μ.map g
  have hγ : γ.fst = μ := by
    change (μ.map g).map Prod.fst = μ
    rw [Measure.map_map measurable_fst hg]
    exact Measure.map_id
  let _ : IsFiniteMeasure γ := Measure.isFiniteMeasure_map μ g
  have hγF : γ ∈ originalSignedFixedMarginalFamily1021
      (⊤ : Submodule ℝ (SignedMeasure (Z × Y))) μ :=
    ⟨hγ,⟨inferInstance,Submodule.mem_top⟩⟩
  have hCut : (γ.restrict D).fst = μ.restrict U := by
    ext V hV
    rw [Measure.fst_apply hV,Measure.restrict_apply (measurable_fst hV)]
    change (μ.map g) (Prod.fst ⁻¹' V ∩ D) = _
    rw [Measure.map_apply hg ((measurable_fst hV).inter hD),preimage_inter,hPre,
      Measure.restrict_apply hV]
    rfl
  refine ⟨hU,fun V => ?_⟩
  constructor
  · intro hCover π hπ
    have hπU : ∀ᵐ z ∂(π.restrict D).fst, z ∈ U := by
      apply Filter.eventually_mem_set.mpr
      apply mem_ae_iff.mpr
      rw [Measure.fst_apply hU.compl,Measure.restrict_apply (measurable_fst hU.compl)]
      have hNo : Prod.fst ⁻¹' Uᶜ ∩ D = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact hx.1 ⟨x,hx.2,rfl⟩
      rw [hNo,measure_empty]
    have hDom : (π.restrict D).fst ≤ μ.restrict U := by
      calc
        (π.restrict D).fst = ((π.restrict D).fst).restrict U :=
          (Measure.restrict_eq_self_of_ae_mem hπU).symm
        _ ≤ μ.restrict U := by
          apply Measure.restrict_mono Subset.rfl
          rw [← hπ.1]
          exact Measure.map_mono Measure.restrict_le_self measurable_fst
    have h0 : μ.restrict U Vᶜ = 0 := by
      rw [Measure.restrict_apply' hU,inter_comm,← Set.sdiff_eq]
      exact hCover
    exact Measure.absolutelyContinuous_of_le hDom h0
  · intro h
    have h0 := h γ hγF
    rw [hCut,Measure.restrict_apply' hU,inter_comm,← Set.sdiff_eq] at h0
    exact h0

theorem fullBand_originalCompactListCell_projectedAvailability_1021
    (μ : Measure Z) [IsProbabilityMeasure μ] {n : ℕ}
    (L : Fin n → Compacts (Z × Y)) (J : Finset (Fin n)) :
    originalCellAvailability_1021 (⊤ : Submodule ℝ (SignedMeasure (Z × Y))) μ
      (originalListBooleanCell_1021 (fun i => (L i : Set (Z × Y))) J)
      (Prod.fst '' originalListBooleanCell_1021 (fun i => (L i : Set (Z × Y))) J) := by
  obtain ⟨C,hC,hEq⟩ := originalCompactListBooleanCell_countableCompact_1021 L J
  rw [hEq]
  exact fullBand_countableCompactCell_projectedAvailability_1021 μ C hC

end

end InvariantsUniversality.InvariantChoice.Concentration1021
