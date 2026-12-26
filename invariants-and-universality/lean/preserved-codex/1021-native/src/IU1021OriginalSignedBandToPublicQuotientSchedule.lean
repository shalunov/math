module

public import PrintedSeparateAccuracies
import all PrintedSimultaneousImprovement
public import IU1021ActualSignedBandNormalization
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

@[expose] public section
open Filter MeasureTheory Set Topology TopologicalSpace
open scoped ENNReal NNReal MeasureTheory Topology

namespace InvariantsUniversality.InvariantChoice.Concentration1021

open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.SeparateAccuracies
open InvariantsUniversality.HKLColoring

noncomputable section

variable {W : Type*} [MeasurableSpace W]

/-- Exactly the positive finite part of H, keeping the actual underlying
signed measure, not the closure of a generated or narrowed family. -/
def positiveMeasurePart1021 (H : Submodule ℝ (SignedMeasure W)) : Set (Measure W) :=
  {q | ∃ hq : IsFiniteMeasure q, @Measure.toSignedMeasure W _ q hq ∈ H}

/-- Project the printed signed band to the already published positive
norm-closed measure ideal. The public closure uses Hahn–Jordan total
variation, which the pinned stock identifies with the original variation
of the signed difference. -/
def signedBandPositiveNormClosedIdeal1021
    (H : Submodule ℝ (SignedMeasure W)) (hi : PositiveIdealPart1021 H)
    (hc : SignedTVClosed1021 H) : PositiveNormClosedMeasureIdeal W where
  laws := positiveMeasurePart1021 H
  solid := by
    intro p hp q hqp
    obtain ⟨pfin,pB⟩ := hp
    let _ : IsFiniteMeasure p := pfin
    let qfin : IsFiniteMeasure q := isFiniteMeasure_of_le p hqp
    let _ : IsFiniteMeasure q := qfin
    exact ⟨qfin, hi _ _ (Measure.zero_le_toSignedMeasure q)
      ((Measure.toSignedMeasure_le_toSignedMeasure_iff _ _).mpr hqp) pB⟩
  add_mem := by
    intro p hp q hq hpf hqf
    obtain ⟨_,hpB⟩ := hp
    obtain ⟨_,hqB⟩ := hq
    let _ : IsFiniteMeasure p := hpf
    let _ : IsFiniteMeasure q := hqf
    refine ⟨inferInstance, ?_⟩
    rw [Measure.toSignedMeasure_add]
    exact H.add_mem hpB hqB
  nat_mul_mem := by
    intro p hp hpf n
    obtain ⟨_,hpB⟩ := hp
    let _ : IsFiniteMeasure p := hpf
    have hn : (n : ℝ≥0∞) • p = (n : ℝ≥0) • p := by
      simpa only [ENNReal.coe_natCast] using (Measure.coe_nnreal_smul (n : ℝ≥0) p)
    show (n : ℝ≥0∞) • p ∈ positiveMeasurePart1021 H
    rw [hn]
    refine ⟨inferInstance, ?_⟩
    rw [Measure.toSignedMeasure_smul, NNReal.smul_def]
    exact H.smul_mem ((n : ℝ≥0) : ℝ) hpB
  closed := by
    intro p q hp hq hP hLim
    refine ⟨hq, hc (fun n => @Measure.toSignedMeasure W _ (p n) (hp n))
      (@Measure.toSignedMeasure W _ q hq) ?_ ?_⟩
    · intro n
      obtain ⟨_,hB⟩ := hP n
      exact hB
    · have h := (ENNReal.tendsto_toReal (a := 0) (by simp)).comp hLim
      change Tendsto (fun n => (finiteMeasureVariationGap q (p n) hq (hp n)).toReal)
        atTop (𝓝 (ENNReal.toReal 0)) at h
      simpa only [finiteMeasureVariationGap, SignedMeasure.totalVariation_eq_variation,
        VectorMeasure.etvDist, ENNReal.toReal_zero] using h

variable {A Z Y : Type*} [MeasurableSpace A] [StandardBorelSpace A]
  [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Literal F for the printed fixed-first-marginal corollary. -/
def originalSignedFixedMarginalFamily1021
    (H : Submodule ℝ (SignedMeasure (Z × Y))) (μ : Measure Z) : Set (Measure (Z × Y)) :=
  {q | q.fst = μ ∧ q ∈ positiveMeasurePart1021 H}

/-- Use the actual published quotient schedule and simultaneous Borel
improvement at the original narrow-compact fixed marginal. The
exhaustion is a proved previous input to this intermediate lemma,
not a proposed new hypothesis for the printed final corollary. -/
theorem originalSignedBandSeparateAccuracy_1021
    (E : Setoid A) (mE : MeasurableSet (graphOf E))
    (P : Set (A × (Z × Y))) (mP : MeasurableSet P)
    (hP : ∀ ⦃a b⦄, E.r a b → JointSection P a = JointSection P b)
    (K : ℕ → A → Compacts (Z × Y))
    (hK : ∀ n, @Measurable A (Compacts (Z × Y)) _ (borel _) (K n))
    (hNest : ∀ a, Monotone (fun n => (K n a : Set (Z × Y))))
    (hEx : ∀ a, JointSection P a = ⋃ n, (K n a : Set (Z × Y)))
    (H : Submodule ℝ (SignedMeasure (Z × Y))) (hi : PositiveIdealPart1021 H)
    (hc : SignedTVClosed1021 H) (μ : Measure Z) [IsProbabilityMeasure μ]
    (ρ : Measure (Z × Y)) [IsFiniteMeasure ρ]
    (hρ : ρ.toSignedMeasure ∈ H) (hρμ : ρ.fst = μ)
    (hCompact : IsCompact {q : ProbabilityMeasure (Z × Y) |
      (q : Measure (Z × Y)) ∈ originalSignedFixedMarginalFamily1021 H μ}) :
    SeparateAccuracyResult E P K (originalSignedFixedMarginalFamily1021 H μ) := by
  let B := signedBandPositiveNormClosedIdeal1021 H hi hc
  have hρB : ρ ∈ B.laws := ⟨inferInstance, hρ⟩
  have hBCompact : IsCompact {q : ProbabilityMeasure (Z × Y) |
      (q : Measure (Z × Y)).fst = μ ∧ (q : Measure (Z × Y)) ∈ B.laws} :=
    hCompact
  exact printed_separate_accuracies_first_band E mE P mP hP K hK hNest hEx
    B μ ρ hρB hρμ hBCompact

omit [StandardBorelSpace A] [MetricSpace Z] [CompactSpace Z] [BorelSpace Z]
  [MetricSpace Y] [CompactSpace Y] [BorelSpace Y] in
/-- On the printed nonempty parameter space, the public score's cap
does not alter the literal infimum on the same family. -/
theorem originalSignedBandUniformScore_eq_iInf_1021
    [Nonempty A] (E : Setoid A) (P : Set (A × (Z × Y)))
    (H : Submodule ℝ (SignedMeasure (Z × Y))) (μ : Measure Z) [IsProbabilityMeasure μ]
    (c : Assignment E (originalSignedFixedMarginalFamily1021 H μ)) :
    uniformScore P E (originalSignedFixedMarginalFamily1021 H μ) c =
      ⨅ a, c.law a (JointSection P a) := by
  let a : A := Classical.choice inferInstance
  have hμa : (c.law a).fst = μ := (c.valid a).1
  change min 1 (⨅ a, c.law a (JointSection P a)) = _
  apply min_eq_right
  calc
    (⨅ a', c.law a' (JointSection P a')) ≤ c.law a (JointSection P a) := iInf_le _ a
    _ ≤ c.law a univ := measure_mono (subset_univ _)
    _ = (c.law a).fst univ := Measure.fst_univ.symm
    _ = 1 := by rw [hμa, measure_univ]

end

end InvariantsUniversality.InvariantChoice.Concentration1021
