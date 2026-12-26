import PrintedRawMissingExtrema841

/-!
# §8.4.1 — A common detected component from individual test scores

All game payoffs below are inverse images of measurable sets under scalar
observations of actual tests. Only the fair split law is used on the tape
square. Identification of the complement with a represented law is separate.
-/

open Set Function Filter MeasureTheory
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.ClassHitTests
open InvariantsUniversality.JPCube (fairHaar)
open scoped ENNReal

namespace InvariantsUniversality.Chapter8.MissingMass
noncomputable section

variable {Y : Type*}

/-- Capacity of an arbitrary raw set under the class law. -/
def testCapacity841 (q : Tape → QuotientCarrier Y) (κ : Measure (QuotientCarrier Y))
    (B : Set Tape) : ℝ≥0∞ :=
  κ (q '' B)

/-- The budget games for observations of single vertical test capacities. -/
def ScoreGames841 (q : Tape → QuotientCarrier Y) (κ : Measure (QuotientCarrier Y)) : Prop :=
  ∀ (U : RawHitTest) (B : Set ℝ≥0∞), MeasurableSet B →
    ∀ v : ℚ, 0 < v → (v : ℝ) < 1 →
      BudgetGameDetermined fairHaar v {r | κ (testImage q U r) ∈ B}

/-- Single-set budget completion gives the measurability of each observation. -/
theorem score_measurable841 (q : Tape → QuotientCarrier Y) (κ : Measure (QuotientCarrier Y))
    (games : ScoreGames841 q κ) (U : RawHitTest) :
    AEMeasurable (fun r => κ (testImage q U r)) fairHaar := by
  change AEMeasurable (fun r => testCapacity841 q κ (vertical U.carrier r)) fairHaar
  exact NullMeasurable.aemeasurable fun B hB =>
    rawBudgetDeterminacy_completion fairHaar _ (games U B hB)

/-- A test majorizing a fair pullback of a maximizer adds only a null set
almost surely. The upper integrand is the observation of the majorant itself. -/
theorem maximizing_majorant_ae841 (q : Tape → QuotientCarrier Y)
    (κ : Measure (QuotientCarrier Y)) [IsFiniteMeasure κ] (games : ScoreGames841 q κ)
    (N : RawHitTest) (best : ∀ U, testScore q κ U ≤ testScore q κ N)
    (W : RawHitTest) (f : Tape → Tape) (hf : MeasurePreserving f fairHaar fairHaar)
    (sub : ∀ r, testImage q N (f r) ⊆ testImage q W r) :
    ∀ᵐ r ∂fairHaar, testImage q W r =ᵐ[κ] testImage q N (f r) := by
  have pull : (∫⁻ r, κ (testImage q N (f r)) ∂fairHaar) = testScore q κ N := by
    have hm : AEMeasurable (fun r => κ (testImage q N r)) (fairHaar.map f) :=
      hf.map_eq.symm ▸ score_measurable841 q κ games N
    exact (lintegral_map' hm hf.aemeasurable).symm.trans
      (congrArg (fun μ : Measure Tape => ∫⁻ r, κ (testImage q N r) ∂μ) hf.map_eq)
  have agree : (fun r => κ (testImage q N (f r))) =ᵐ[fairHaar]
      (fun r => κ (testImage q W r)) :=
    ae_eq_of_ae_le_of_lintegral_le (Eventually.of_forall fun r => measure_mono (sub r))
      (ne_top_of_le_ne_top (measure_ne_top κ univ)
        (fair_lintegral_bounded _ fun _ => measure_mono (subset_univ _)))
      (score_measurable841 q κ games W) ((best W).trans_eq pull.symm)
  filter_upwards [agree] with r hr
  apply ae_eq_set.mpr
  constructor
  · change κ (testImage q N (f r)) = κ (testImage q W r) at hr
    rw [measure_sdiff (sub r) (quotient_measurable _).nullMeasurableSet
      (measure_ne_top κ _), ← hr, tsub_self]
  · rw [sdiff_eq_empty.mpr (sub r), measure_empty]

/-- Both split images agree with the same combined test on one tape. Pulling
this fact back by the inverse split transfers it to two independent tapes. -/
theorem split_agreement841 (q : Tape → QuotientCarrier Y)
    (κ : Measure (QuotientCarrier Y)) [IsFiniteMeasure κ] (games : ScoreGames841 q κ)
    (N : RawHitTest) (best : ∀ U, testScore q κ U ≤ testScore q κ N) :
    ∀ᵐ z ∂(fairHaar.prod fairHaar), SameModLaw κ (testImage q N z.2) (testImage q N z.1) := by
  have left := maximizing_majorant_ae841 q κ games N best (testCombineSplit N)
    (Prod.fst ∘ split) ⟨measurable_fst.comp split_continuous.measurable, first_split_fair⟩
    (fun r => subset_union_left.trans (testCombineSplit_image q N r))
  have right := maximizing_majorant_ae841 q κ games N best (testCombineSplit N)
    (Prod.snd ∘ split) ⟨measurable_snd.comp split_continuous.measurable, second_split_fair⟩
    (fun r => subset_union_right.trans (testCombineSplit_image q N r))
  have both : ∀ᵐ r ∂fairHaar,
      SameModLaw κ (testImage q N (split r).2) (testImage q N (split r).1) := by
    filter_upwards [left, right] with r hl hr
    exact ae_eq_set.mp (hr.symm.trans hl)
  have inverse : MeasurePreserving join (fairHaar.prod fairHaar) fairHaar :=
    MeasurePreserving.symm splitHomeomorph.toMeasurableEquiv split_measurePreserving
  filter_upwards [inverse.quasiMeasurePreserving.ae both] with z hz
  simpa only [split_join] using hz

/-- The complement of the common image escapes all raw hit tests. -/
theorem noRawHit_complement841 (q : Tape → QuotientCarrier Y)
    (κ : Measure (QuotientCarrier Y)) [IsFiniteMeasure κ] (games : ScoreGames841 q κ)
    (N : RawHitTest) (best : ∀ U, testScore q κ U ≤ testScore q κ N)
    (D : Set (QuotientCarrier Y)) (eq : ∀ᵐ r ∂fairHaar, SameModLaw κ (testImage q N r) D) :
    NoRawHit q (κ.restrict Dᶜ) := by
  intro U
  have pair := maximizing_majorant_ae841 q κ games N best (testPairMajorant N U)
    id (MeasurePreserving.id fairHaar) (testImage_mono q (testPairMajorant_left N U))
  filter_upwards [pair, eq] with r hp hd
  have sub : testImage q U r ≤ᵐ[κ] testImage q (testPairMajorant N U) r :=
    Eventually.of_forall fun _ h => testImage_mono q (testPairMajorant_right N U) r h
  rw [Measure.restrict_apply (quotient_measurable _)]
  exact ae_le_set.mp (sub.trans (hp.trans (ae_eq_set.mpr hd)).le)

/-- A maximizing test with a single exceptional set for every absolutely
continuous law. The final containment is almost sure separately for each test. -/
theorem common_measured_capacity841 (q : Tape → QuotientCarrier Y)
    (κ : Measure (QuotientCarrier Y)) [IsProbabilityMeasure κ] (games : ScoreGames841 q κ) :
    ∃ (N : RawHitTest) (D : Set (QuotientCarrier Y)) (Z : Set Tape),
      (∀ U, testScore q κ U ≤ testScore q κ N) ∧
      MeasurableSet Z ∧ fairHaar Z = 0 ∧
      (∀ r ∉ Z, ∀ η : Measure (QuotientCarrier Y),
        η ≪ κ → SameModLaw η (testImage q N r) D) ∧
      (∀ U : RawHitTest, ∀ᵐ r ∂fairHaar, κ (testImage q U r \ D) = 0) := by
  obtain ⟨N, best⟩ := exists_maximizing_test q κ
  obtain ⟨s, hs⟩ := (Measure.ae_ae_of_ae_prod (split_agreement841 q κ games N best)).exists
  let D := testImage q N s
  have eq : ∀ᵐ r ∂fairHaar, SameModLaw κ (testImage q N r) D := hs
  obtain ⟨Z, hZ, h0, common⟩ := same_common_exception eq
  refine ⟨N, D, Z, best, hZ, h0, common, ?_⟩
  intro U
  filter_upwards [noRawHit_complement841 q κ games N best D eq U] with r hr
  rw [Measure.restrict_apply (quotient_measurable _)] at hr
  exact hr

#print axioms testCapacity841
#print axioms ScoreGames841
#print axioms score_measurable841
#print axioms maximizing_majorant_ae841
#print axioms split_agreement841
#print axioms noRawHit_complement841
#print axioms common_measured_capacity841

end
end InvariantsUniversality.Chapter8.MissingMass
