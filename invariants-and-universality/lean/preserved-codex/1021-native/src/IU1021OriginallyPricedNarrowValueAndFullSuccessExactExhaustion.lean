module

public import IU1021OriginalCompactListMRepresentativesAndRationalQuota
public import IU1021ActualCompactProbabilityNarrowBorelKernelEquivalence
import all PrintedSeparateAccuracies
import all PrintedSimultaneousImprovement

@[expose] public section
open Filter MeasureTheory Set Topology TopologicalSpace
open scoped BigOperators ENNReal MeasureTheory Topology

namespace InvariantsUniversality.InvariantChoice.Concentration1021

open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.SeparateAccuracies
open InvariantsUniversality.HKLColoring

noncomputable section

variable {X Z Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Original B(α): countable Borel cover, one exhaustion column per
piece, all nonempty finite same-class panels, and all rational prices. -/
def OriginalConcentrationPriceCover1021
    (E : Setoid X) (K : ℕ → X → Compacts (Z × Y))
    (H : Submodule ℝ (SignedMeasure (Z × Y))) (hi : PositiveIdealPart1021 H)
    (hc : SignedTVClosed1021 H) (μ : Measure Z) [IsProbabilityMeasure μ]
    (hne : (originalSignedFixedMarginalFamily1021 H μ).Nonempty)
    (α : ℝ≥0∞) : Prop :=
  ∃ stage : ℕ → ℕ, ∃ V : ℕ → Set X, (∀ k, MeasurableSet (V k)) ∧
    (∀ x, ∃ k, x ∈ V k) ∧
    ∀ k n, 0 < n → ∀ w : Fin n → X, (∀ i j, E.r (w i) (w j)) →
      (∀ i, w i ∈ V k) →
      ∀ r : Fin n → ℚ, (∀ i, 0 ≤ r i) → (∑ i, r i) = 1 →
        α.toReal ≤ originalCompactListM_1021 H hi hc μ hne (fun i => K (stage k) (w i)) r

omit [StandardBorelSpace X] [Nonempty X] in
theorem originalConcentrationPriceCover_iff_publicCover_1021
    (E : Setoid X) (K : ℕ → X → Compacts (Z × Y))
    (H : Submodule ℝ (SignedMeasure (Z × Y))) (hi : PositiveIdealPart1021 H)
    (hc : SignedTVClosed1021 H) (μ : Measure Z) [IsProbabilityMeasure μ]
    (hne : (originalSignedFixedMarginalFamily1021 H μ).Nonempty)
    (hComp : IsCompact {q : ProbabilityMeasure (Z × Y) |
      (q : Measure (Z × Y)) ∈ originalSignedFixedMarginalFamily1021 H μ})
    (α : ℝ≥0∞) (hα : α ≠ ∞) :
    OriginalConcentrationPriceCover1021 E K H hi hc μ hne α ↔
      CompactColumnCover E K (originalSignedFixedMarginalFamily1021 H μ) α := by
  constructor
  · rintro ⟨stage,V,hV,hCover,hPrice⟩
    refine ⟨stage,V,hV,hCover,?_⟩
    intro k a n w hw
    by_cases hn : n = 0
    · subst n
      obtain ⟨π,hπ⟩ := hne
      exact ⟨π,hπ,fun i => Fin.elim0 i⟩
    · apply (originalCompactListQuota_iff_M_1021 H hi hc μ hne hComp
        (fun i => K (stage k) (w i)) α hα).mpr
      exact hPrice k n (Nat.pos_of_ne_zero hn) w
        (fun i j => E.trans (E.symm (hw i).1) (hw j).1) (fun i => (hw i).2)
  · rintro ⟨stage,V,hV,hCover,hHit⟩
    refine ⟨stage,V,hV,hCover,?_⟩
    intro k n hn w hw hPiece
    let i₀ : Fin n := ⟨0,hn⟩
    have h := hHit k (w i₀) n w (fun i => ⟨hw i₀ i,hPiece i⟩)
    exact (originalCompactListQuota_iff_M_1021 H hi hc μ hne hComp
      (fun i => K (stage k) (w i)) α hα).mp h

/-- Literal invariant Borel assignments into the narrow topology of
exactly the original probability body, not event maps on a substitute. -/
structure OriginalNarrowConcentrationAssignment1021
    (E : Setoid X) (F : Set (Measure (Z × Y))) where
  law : X → {q : ProbabilityMeasure (Z × Y) | (q : Measure (Z × Y)) ∈ F}
  measurableLaw : @Measurable X _ _ (borel _) law
  invariantLaw : ∀ ⦃x y⦄, E.r x y → law x = law y

/-- All original value and full-success conclusions for an arbitrary
compatible compact exhaustion and arbitrary actual representatives
(as established by M's independence). The separate theorem that every
printed Borel Kσ input has such an exhaustion is not assumed as a
replacement for the final §10.2.1 statement. -/
theorem originalConcentration_value_and_fullSuccess_from_exactExhaustion_1021
    (E : Setoid X) (hE : MeasurableSet (graphOf E))
    (P : Set (X × (Z × Y))) (hPm : MeasurableSet P)
    (hP : ∀ ⦃x y⦄, E.r x y → JointSection P x = JointSection P y)
    (K : ℕ → X → Compacts (Z × Y))
    (hKm : ∀ n, @Measurable X (Compacts (Z × Y)) _ (borel _) (K n))
    (hNest : ∀ x, Monotone (fun n => (K n x : Set (Z × Y))))
    (hEx : ∀ x, JointSection P x = ⋃ n, (K n x : Set (Z × Y)))
    (H : Submodule ℝ (SignedMeasure (Z × Y))) (hi : PositiveIdealPart1021 H)
    (hc : SignedTVClosed1021 H) (μ : Measure Z) [IsProbabilityMeasure μ]
    (hne : (originalSignedFixedMarginalFamily1021 H μ).Nonempty)
    (hComp : IsCompact {q : ProbabilityMeasure (Z × Y) |
      (q : Measure (Z × Y)) ∈ originalSignedFixedMarginalFamily1021 H μ}) :
    IsGreatest
      (Set.range (fun b : OriginalNarrowConcentrationAssignment1021 E
          (originalSignedFixedMarginalFamily1021 H μ) =>
        ⨅ x, ((b.law x).val : Measure (Z × Y)) (JointSection P x)))
      (sSup (insert 0 {α | 0 < α ∧ α < 1 ∧ OriginalConcentrationPriceCover1021 E K H hi hc μ hne α})) ∧
    ((∃ b : OriginalNarrowConcentrationAssignment1021 E (originalSignedFixedMarginalFamily1021 H μ),
        ∀ x, ((b.law x).val : Measure (Z × Y)) (JointSection P x) = 1) ↔
      ∀ j : ℕ, 2 ≤ j → OriginalConcentrationPriceCover1021 E K H hi hc μ hne
        (1 - (j : ℝ≥0∞)⁻¹)) := by
  let F := originalSignedFixedMarginalFamily1021 H μ
  have hProb (q : Measure (Z × Y)) (hq : q ∈ F) : q univ = 1 := by
    rw [← Measure.fst_univ,hq.1,measure_univ]
  have hne' := hne
  obtain ⟨ρ,hρ⟩ := hne'
  obtain ⟨hρFin,hρH⟩ := hρ.2
  let _ : IsFiniteMeasure ρ := hρFin
  have hSched := originalSignedBandSeparateAccuracy_1021 E hE P hPm hP K hKm hNest hEx
    H hi hc μ ρ hρH hρ.1 hComp
  let box (a : Assignment E F) : OriginalNarrowConcentrationAssignment1021 E F :=
    ⟨assignmentNarrowBox_1021 E F hProb a,assignmentNarrowBox_measurable_1021 E F hProb a hComp,
      by
        intro x y h
        exact assignmentNarrowBox_invariant_1021 E F hProb a h⟩
  let unbox (b : OriginalNarrowConcentrationAssignment1021 E F) : Assignment E F :=
    narrowBoxAssignment_1021 E F hComp b.law b.measurableLaw b.invariantLaw
  have hLevels : CoverLevels E K F =
      {α | 0 < α ∧ α < 1 ∧ OriginalConcentrationPriceCover1021 E K H hi hc μ hne α} := by
    ext α
    change (0 < α ∧ α < 1 ∧ CompactColumnCover E K F α) ↔
      (0 < α ∧ α < 1 ∧ OriginalConcentrationPriceCover1021 E K H hi hc μ hne α)
    constructor
    · rintro ⟨h0,h1,h⟩
      exact ⟨h0,h1,(originalConcentrationPriceCover_iff_publicCover_1021 E K H hi hc μ hne hComp
        α (h1.trans ENNReal.one_lt_top).ne).mpr h⟩
    · rintro ⟨h0,h1,h⟩
      exact ⟨h0,h1,(originalConcentrationPriceCover_iff_publicCover_1021 E K H hi hc μ hne hComp
        α (h1.trans ENNReal.one_lt_top).ne).mp h⟩
  rw [← hLevels]
  have hUpper (a : Assignment E F) :
      uniformScore P E F a ≤ sSup (insert 0 (CoverLevels E K F)) := by
    by_contra! h
    obtain ⟨α,h0,h1⟩ := exists_between h
    have hα0 : 0 < α := bot_le.trans_lt h0
    have hα1 : α < 1 := h1.trans_le (min_le_left _ _)
    have hAbove (x : X) : α < score P E F a x :=
      h1.trans_le ((min_le_right _ _).trans (iInf_le _ x))
    have hGood := compact_good_cover_from_assignment E P K hKm hNest hEx F hProb α a hAbove
    have hαmem : α ∈ insert 0 (CoverLevels E K F) := Or.inr ⟨hα0,hα1,hGood⟩
    exact (not_lt_of_ge (le_sSup hαmem)) h0
  constructor
  · obtain ⟨a,ha⟩ := hSched.best
    refine ⟨⟨box a,?_⟩,?_⟩
    · exact (originalSignedBandUniformScore_eq_iInf_1021 E P H μ a).symm.trans ha
    · rintro _ ⟨b,rfl⟩
      exact (originalSignedBandUniformScore_eq_iInf_1021 E P H μ (unbox b)).symm.trans_le (hUpper (unbox b))
  · constructor
    · rintro ⟨b,hb⟩ j hj
      have h := hSched.full.mp ⟨unbox b,hb⟩ j hj
      exact (originalConcentrationPriceCover_iff_publicCover_1021 E K H hi hc μ hne hComp _
        ((arithmetic_separate_threshold j hj).2.trans ENNReal.one_lt_top).ne).mpr h
    · intro h
      have h' := hSched.full.mpr fun j hj =>
        (originalConcentrationPriceCover_iff_publicCover_1021 E K H hi hc μ hne hComp _
          ((arithmetic_separate_threshold j hj).2.trans ENNReal.one_lt_top).ne).mp (h j hj)
      obtain ⟨a,ha⟩ := h'
      exact ⟨box a,ha⟩

end

end InvariantsUniversality.InvariantChoice.Concentration1021
