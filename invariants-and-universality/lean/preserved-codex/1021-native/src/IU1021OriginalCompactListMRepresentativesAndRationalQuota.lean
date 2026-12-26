module

public import IU1021OriginalCompactListBooleanCellsAndLiteralM

@[expose] public section
open Filter MeasureTheory Set Topology TopologicalSpace
open scoped BigOperators ENNReal MeasureTheory Topology

namespace InvariantsUniversality.InvariantChoice.Concentration1021

open InvariantsUniversality.Transport.Quotas
open InvariantsUniversality.Transport.SeparateAccuracies

noncomputable section

variable {Z Y : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

omit [MetricSpace Z] [CompactSpace Z] [BorelSpace Z]
  [MetricSpace Y] [CompactSpace Y] [BorelSpace Y] in
/-- An actual Borel representative exists for every cell. It is the RN
carrier of a lift in the original F, not of an unrelated dominating
measure or a substituted capacity. -/
theorem exists_originalCellAvailability_1021
    (H : Submodule ℝ (SignedMeasure (Z × Y))) (hi : PositiveIdealPart1021 H)
    (hc : SignedTVClosed1021 H) (μ : Measure Z) [IsProbabilityMeasure μ]
    (hne : (originalSignedFixedMarginalFamily1021 H μ).Nonempty) (C : Set (Z × Y)) :
    ∃ A : Set Z, originalCellAvailability_1021 H μ C A := by
  obtain ⟨T,hT,hNull⟩ := originalSignedFixedMarginal_cellCarrier_attained_1021 H hi hc μ hne C
  obtain ⟨hTfin,_⟩ := hT.2
  let _ : IsFiniteMeasure T := hTfin
  let ν := (T.restrict C).fst
  let _ : IsFiniteMeasure ν := Measure.isFiniteMeasure_map (T.restrict C) Prod.fst
  have hAC : ν ≪ μ := by
    rw [← hT.1]
    exact Measure.absolutelyContinuous_restrict.map measurable_fst
  let A := {z | 0 < ν.rnDeriv μ z}
  refine ⟨A,measurableSet_lt measurable_const (Measure.measurable_rnDeriv _ _),fun U => ?_⟩
  have hz : μ (A \ U) = 0 ↔ ν Uᶜ = 0 := by
    have hSet : {z | 0 < ν.rnDeriv μ z ∧ z ∉ U} = A \ U := by
      ext z
      simp [A]
    simpa only [ae_iff,not_imp,hSet] using rnPositiveCarrier_ae_subsets_iff_null_map_1021 ν μ hAC U
  exact hz.trans (hNull U)

/-- The value M for exactly the supplied compact list and prices. It
chooses any available representatives; the equality below verifies
that no chosen representative can change this value. -/
def originalCompactListM_1021
    (H : Submodule ℝ (SignedMeasure (Z × Y))) (hi : PositiveIdealPart1021 H)
    (hc : SignedTVClosed1021 H) (μ : Measure Z) [IsProbabilityMeasure μ]
    (hne : (originalSignedFixedMarginalFamily1021 H μ).Nonempty)
    {n : ℕ} (L : Fin n → Compacts (Z × Y)) (r : Fin n → ℚ) : ℝ :=
  let L' (i : Fin n) := (L i : Set (Z × Y))
  let A (J : Finset (Fin n)) := Classical.choose
    (exists_originalCellAvailability_1021 H hi hc μ hne (originalListBooleanCell_1021 L' J))
  ∫ z, originalFiniteAvailabilityMax_1021 A (originalListCellScore_1021 r) z ∂μ

theorem originalCompactListM_isGreatest_1021
    (H : Submodule ℝ (SignedMeasure (Z × Y))) (hi : PositiveIdealPart1021 H)
    (hc : SignedTVClosed1021 H) (μ : Measure Z) [IsProbabilityMeasure μ]
    (hne : (originalSignedFixedMarginalFamily1021 H μ).Nonempty)
    {n : ℕ} (L : Fin n → Compacts (Z × Y)) (r : Fin n → ℚ) (hr : ∀ i, 0 ≤ r i) :
    IsGreatest
      (Set.range (fun π : originalSignedFixedMarginalFamily1021 H μ =>
        ∑ i, (r i : ℝ) * π.val.real (L i : Set (Z × Y))))
      (originalCompactListM_1021 H hi hc μ hne L r) := by
  unfold originalCompactListM_1021
  apply originalOneMarginalPrintedM_isGreatest_1021 H hi hc μ hne _
    (fun i => (L i).isCompact.isClosed.measurableSet) _ _ r hr
  intro J
  exact Classical.choose_spec (exists_originalCellAvailability_1021 H hi hc μ hne
    (originalListBooleanCell_1021 (fun i => (L i : Set (Z × Y))) J))

theorem originalCompactListM_eq_any_representatives_1021
    (H : Submodule ℝ (SignedMeasure (Z × Y))) (hi : PositiveIdealPart1021 H)
    (hc : SignedTVClosed1021 H) (μ : Measure Z) [IsProbabilityMeasure μ]
    (hne : (originalSignedFixedMarginalFamily1021 H μ).Nonempty)
    {n : ℕ} (L : Fin n → Compacts (Z × Y)) (r : Fin n → ℚ) (hr : ∀ i, 0 ≤ r i)
    (A : Finset (Fin n) → Set Z)
    (hA : ∀ J, originalCellAvailability_1021 H μ
      (originalListBooleanCell_1021 (fun i => (L i : Set (Z × Y))) J) (A J)) :
    originalCompactListM_1021 H hi hc μ hne L r =
      ∫ z, originalFiniteAvailabilityMax_1021 A (originalListCellScore_1021 r) z ∂μ := by
  have h1 := originalCompactListM_isGreatest_1021 H hi hc μ hne L r hr
  have h2 := originalOneMarginalPrintedM_isGreatest_1021 H hi hc μ hne
    (fun i => (L i : Set (Z × Y))) (fun i => (L i).isCompact.isClosed.measurableSet) A hA r hr
  exact (h2.2 h1.1).antisymm (h1.2 h2.1)

/-- This is the exact original finite-price test, now with M (not a
proxy support function) on the right and the same F on the left. -/
theorem originalCompactListQuota_iff_M_1021
    (H : Submodule ℝ (SignedMeasure (Z × Y))) (hi : PositiveIdealPart1021 H)
    (hc : SignedTVClosed1021 H) (μ : Measure Z) [IsProbabilityMeasure μ]
    (hne : (originalSignedFixedMarginalFamily1021 H μ).Nonempty)
    (hComp : IsCompact {q : ProbabilityMeasure (Z × Y) |
      (q : Measure (Z × Y)) ∈ originalSignedFixedMarginalFamily1021 H μ})
    {n : ℕ} (L : Fin n → Compacts (Z × Y)) (α : ℝ≥0∞) (hα : α ≠ ∞) :
    (∃ π ∈ originalSignedFixedMarginalFamily1021 H μ, ∀ i, α ≤ π (L i : Set (Z × Y))) ↔
      ∀ r : Fin n → ℚ, (∀ i, 0 ≤ r i) → (∑ i, r i) = 1 →
        α.toReal ≤ originalCompactListM_1021 H hi hc μ hne L r := by
  let F := originalSignedFixedMarginalFamily1021 H μ
  let G := {q : ProbabilityMeasure (Z × Y) | (q : Measure (Z × Y)) ∈ F}
  have box (π : F) : IsProbabilityMeasure π.val := ⟨by
    rw [← Measure.fst_univ,π.property.1,measure_univ]⟩
  have hG : G.Nonempty := by
    obtain ⟨π,hπ⟩ := hne
    exact ⟨⟨π,box ⟨π,hπ⟩⟩,hπ⟩
  rw [originalSignedFixedMarginal_panel_quota_iff_rational_score_1021 H μ hComp hG L α hα]
  have hEq (r : Fin n → ℚ) (hr : ∀ i, 0 ≤ r i) :
      quotaSupport (fun q : G => ∑ i, (r i : ℝ) *
        (q.val : Measure (Z × Y)).real (L i : Set (Z × Y))) =
      originalCompactListM_1021 H hi hc μ hne L r := by
    have hRange :
        (Set.range (fun q : G => ∑ i, (r i : ℝ) *
          (q.val : Measure (Z × Y)).real (L i : Set (Z × Y)))) =
        Set.range (fun q : F => ∑ i, (r i : ℝ) * q.val.real (L i : Set (Z × Y))) := by
      ext v
      constructor
      · rintro ⟨q,rfl⟩
        exact ⟨⟨q.val,q.property⟩,rfl⟩
      · rintro ⟨q,rfl⟩
        exact ⟨⟨⟨q.val,box q⟩,q.property⟩,rfl⟩
    rw [quotaSupport,hRange]
    exact (originalCompactListM_isGreatest_1021 H hi hc μ hne L r hr).csSup_eq
  exact ⟨fun h r hr h1 => (h r hr h1).trans_eq (hEq r hr),
    fun h r hr h1 => (h r hr h1).trans_eq (hEq r hr).symm⟩

end

end InvariantsUniversality.InvariantChoice.Concentration1021
