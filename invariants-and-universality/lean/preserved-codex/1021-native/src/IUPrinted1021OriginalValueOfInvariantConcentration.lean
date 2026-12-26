import IU1021OriginallyPricedNarrowValueAndFullSuccessExactExhaustion
import IU1021ActualPublicSaintRaymondBorelCompactExhaustion
import IU1021FullBandExactPointwiseFibreMaximumAndOriginalM
import PrintedSimultaneousImprovement

open Function Filter MeasureTheory Set Topology TopologicalSpace
open scoped BigOperators ENNReal MeasureTheory Topology

namespace InvariantsUniversality.InvariantChoice.Concentration1021

open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.HKLColoring

noncomputable section

variable {W : Type*} [MeasurableSpace W]

/-- The signed norm-closed order ideal from the printed theorem. The
solidity clause concerns the entire signed space (comparison of the
variation measures), not merely the positive cone. Sequential
closure for the actual total-variation norm is its usual closure. -/
structure OriginalSignedMeasureTVBand1021 (W : Type*) [MeasurableSpace W] where
  carrier : Submodule ℝ (SignedMeasure W)
  solid : ∀ s t : SignedMeasure W, s.variation ≤ t.variation → t ∈ carrier → s ∈ carrier
  closed : SignedTVClosed1021 carrier

theorem OriginalSignedMeasureTVBand1021.positiveIdeal
    (H : OriginalSignedMeasureTVBand1021 W) : PositiveIdealPart1021 H.carrier := by
  intro s t hs hst htH
  have ht : 0 ≤ t := hs.trans hst
  have hs' := (VectorMeasure.le_restrict_univ_iff_le _ _).mpr hs
  have ht' := (VectorMeasure.le_restrict_univ_iff_le _ _).mpr ht
  let a := s.toMeasureOfZeroLE univ MeasurableSet.univ hs'
  let b := t.toMeasureOfZeroLE univ MeasurableSet.univ ht'
  have ha : a.toSignedMeasure = s := SignedMeasure.toMeasureOfZeroLE_toSignedMeasure s hs'
  have hb : b.toSignedMeasure = t := SignedMeasure.toMeasureOfZeroLE_toSignedMeasure t ht'
  have hab : a ≤ b := (Measure.toSignedMeasure_le_toSignedMeasure_iff _ _).mp (by simpa only [ha,hb] using hst)
  apply H.solid s t _ htH
  rw [← ha,← hb,Measure.variation_toSignedMeasure,Measure.variation_toSignedMeasure]
  exact hab

def OriginalSignedMeasureTVBand1021.full (W : Type*) [MeasurableSpace W] :
    OriginalSignedMeasureTVBand1021 W where
  carrier := ⊤
  solid _ _ _ _ := Submodule.mem_top
  closed _ _ _ _ := Submodule.mem_top

variable {X Z Y : Type*}
  [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
  [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- §10.2.1 inv:concentration: the exact original full corollary.
From an arbitrary Borel Kσ graph at the original signed band and
narrowly compact fixed-marginal body, construct the Borel increasing
exhaustion and give the attained max, rational-priced B(α), and exact
full-success characterization. The same result for every compatible
exhaustion, and arbitrary availability representatives, is available
from the component lemmas used here. -/
theorem printed1021_value_of_invariant_concentration
    (_nonemptyZ : Nonempty Z) (_nonemptyY : Nonempty Y)
    (E : Setoid X) (hE : MeasurableSet (graphOf E))
    (P : Set (X × (Z × Y))) (hPm : MeasurableSet P)
    (hP : ∀ ⦃x y⦄, E.r x y → JointSection P x = JointSection P y)
    (hSigma : ∀ x, IsSigmaCompact (Prod.mk x ⁻¹' P))
    (H : OriginalSignedMeasureTVBand1021 (Z × Y))
    (μ : Measure Z) [IsProbabilityMeasure μ]
    (hne : (originalSignedFixedMarginalFamily1021 H.carrier μ).Nonempty)
    (hComp : IsCompact {q : ProbabilityMeasure (Z × Y) |
      (q : Measure (Z × Y)) ∈ originalSignedFixedMarginalFamily1021 H.carrier μ}) :
    ∃ K : ℕ → X → Compacts (Z × Y),
      (∀ n, @Measurable X (Compacts (Z × Y)) _ (borel _) (K n)) ∧
      (∀ x, Monotone (fun n => (K n x : Set (Z × Y)))) ∧
      (∀ x, JointSection P x = ⋃ n, (K n x : Set (Z × Y))) ∧
      IsGreatest
        (Set.range (fun b : OriginalNarrowConcentrationAssignment1021 E
            (originalSignedFixedMarginalFamily1021 H.carrier μ) =>
          ⨅ x, ((b.law x).val : Measure (Z × Y)) (JointSection P x)))
        (sSup (insert 0 {α | 0 < α ∧ α < 1 ∧
          OriginalConcentrationPriceCover1021 E K H.carrier H.positiveIdeal H.closed μ hne α})) ∧
      ((∃ b : OriginalNarrowConcentrationAssignment1021 E (originalSignedFixedMarginalFamily1021 H.carrier μ),
          ∀ x, ((b.law x).val : Measure (Z × Y)) (JointSection P x) = 1) ↔
        ∀ j : ℕ, 2 ≤ j →
          OriginalConcentrationPriceCover1021 E K H.carrier H.positiveIdeal H.closed μ hne
            (1 - (j : ℝ≥0∞)⁻¹)) := by
  obtain ⟨K,hKm,hNest,hEx⟩ := ordinary_borel_monotoneCompactExhaustion_1021 P hPm hSigma
  exact ⟨K,hKm,hNest,hEx,originalConcentration_value_and_fullSuccess_from_exactExhaustion_1021
    E hE P hPm hP K hKm hNest hEx H.carrier H.positiveIdeal H.closed μ hne hComp⟩

omit [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [Nonempty X] in
/-- The full-band formula in the printed proof, with the actual original
finite-list fibre maximum and no ideal-closure premise on the caller. -/
theorem printed1021_fullBand_M_eq_actual_FibreMax [Nonempty Y]
    (μ : Measure Z) [IsProbabilityMeasure μ]
    (hne : (originalSignedFixedMarginalFamily1021
      (OriginalSignedMeasureTVBand1021.full (Z × Y)).carrier μ).Nonempty)
    {n : ℕ} (L : Fin n → Compacts (Z × Y)) (r : Fin n → ℚ) (hr : ∀ i, 0 ≤ r i) :
    originalCompactListM_1021 (OriginalSignedMeasureTVBand1021.full (Z × Y)).carrier
      (OriginalSignedMeasureTVBand1021.full (Z × Y)).positiveIdeal
      (OriginalSignedMeasureTVBand1021.full (Z × Y)).closed μ hne L r =
      ∫ z, sSup (Set.range (originalFibreListScore_1021 L r z)) ∂μ :=
  fullBand_originalCompactListM_eq_integral_actualFibreMax_1021 μ
    (OriginalSignedMeasureTVBand1021.full (Z × Y)).positiveIdeal
    (OriginalSignedMeasureTVBand1021.full (Z × Y)).closed hne L r hr

#print axioms printed1021_value_of_invariant_concentration
#print axioms printed1021_fullBand_M_eq_actual_FibreMax
#print axioms originalCompactListM_eq_any_representatives_1021
#print axioms originalConcentration_value_and_fullSuccess_from_exactExhaustion_1021

end

end InvariantsUniversality.InvariantChoice.Concentration1021
