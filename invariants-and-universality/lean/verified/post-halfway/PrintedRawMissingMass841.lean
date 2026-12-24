import PrintedRawMissingExtrema841
import PrintedRawRepresentedPart844

open Set Function Filter MeasureTheory Topology
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.ClassHitTests
open InvariantsUniversality.JPCube (fairHaar)
open scoped ENNReal Topology BigOperators
namespace InvariantsUniversality.Chapter8.MissingMass
noncomputable section

/-- These are the concrete local game instances supplied by the printed
determinacy premise. The fair-tape instance supplies completed raw sets
on the tape and, by the explicit interleaving homeomorphism, on its
square. The other instances are the sparse-tree and dyadic games of the
positive-part lemma, for every law to which it will be applied. -/
structure MissingMassLocalGames {Y : Type*} (q : Tape→QuotientCarrier Y) : Prop where
  tape : RawTapeDeterminacy
  sparse : ∀ τ : Measure (QuotientCarrier Y),IsProbabilityMeasure τ→LocallyDeterminedSparseGames q τ
  lottery : ∀ τ : Measure (QuotientCarrier Y),IsProbabilityMeasure τ→LotteryGameDetermined q τ

/-- The largest represented sublaw and all four optimizations use the
original arbitrary quotient. The final clause has one actual test,
one subset, and one raw Borel null exception before quantifying over
every absolutely continuous reweighting. -/
theorem printed_missing_mass_8_4_1 {Y : Type*} (q : Tape→QuotientCarrier Y)
    (surj : Surjective q) (count : ∀ y,(q⁻¹' {y}).Countable)
    (κ : Measure (QuotientCarrier Y)) [IsProbabilityMeasure κ] (games : MissingMassLocalGames q) :
    ∃ (R : Measure (QuotientCarrier Y)) (N : RawHitTest) (D : Set (QuotientCarrier Y)) (Z : Set Tape),
      LargestRepresented q κ R ∧ R=κ.restrict Dᶜ ∧
      IsGreatest {s : ℝ | ∃ ρ : Measure Tape,IsFiniteMeasure ρ ∧
        (∀ K : Set Tape,IsCompact K→ρ K≤κ (q '' K)) ∧ ρ.real univ=s} (R.real univ) ∧
      IsLeast {x : ℝ | ∃ ν : Measure (QuotientCarrier Y),IsProbabilityMeasure ν ∧
        RawRepresented q ν ∧ rawSetDistance κ ν=x} (1-R.real univ) ∧
      IsGreatest (range (fairIterateGap κ)) (1-R.real univ) ∧
      IsGreatest (range (fun U : RawHitTest=>∫ r,κ.real (q '' vertical U.carrier r) ∂fairHaar))
        (1-R.real univ) ∧
      (∫ r,κ.real (q '' vertical N.carrier r) ∂fairHaar)=1-R.real univ ∧
      MeasurableSet Z ∧ fairHaar Z=0 ∧
      (∀ r∉Z,SameModLaw κ (q '' vertical N.carrier r) D) ∧
      (∀ η : Measure (QuotientCarrier Y),IsProbabilityMeasure η→η ≪ κ→
        LargestRepresented q η (η.restrict Dᶜ) ∧
        (∀ r∉Z,SameModLaw η (q '' vertical N.carrier r) D) ∧
        ∀ U : RawHitTest,(∫ r,η.real (q '' vertical U.carrier r) ∂fairHaar)≤
          ∫ r,η.real (q '' vertical N.carrier r) ∂fairHaar) := by
  let ad := games.tape
  have recover (τ : Measure (QuotientCarrier Y)) (p : IsProbabilityMeasure τ) (n : NoRawHit q τ) :
      ∃ σ : Measure (QuotientCarrier Y),RawRepresented q σ ∧ σ≤τ ∧ σ≠0 := by
    let _ : IsProbabilityMeasure τ := p
    exact printed_positive_represented_part_8_4_4 q surj count τ n
      (rawTapeDet_trace ad q) (games.sparse τ p) (games.lottery τ p)
  obtain ⟨N,best⟩ := exists_maximizing_test q κ
  obtain ⟨D,eq⟩ := exists_common_test_image ad q κ N best
  obtain ⟨Z,zm,z0,z⟩ := same_common_exception eq
  let R := κ.restrict Dᶜ
  have lr : LargestRepresented q κ R := largest_commonD ad q count recover κ κ
    (Measure.AbsolutelyContinuous.rfl) N best D eq
  have mass : 1-R.real univ=κ.real D := by
    have h := measureReal_add_measureReal_compl (μ:=κ) (quotient_measurable D)
    rw [probReal_univ] at h
    rw [measureReal_restrict_apply_univ]
    linarith
  have nmax : (∫ r,κ.real (q '' vertical N.carrier r) ∂fairHaar)=1-R.real univ := by
    rw [printed_test_score_is_actual_integral ad,testScore_of_commonD q κ N D eq,mass]
    rfl
  have scoreBound {η : Measure (QuotientCarrier Y)} [IsFiniteMeasure η]
      (h : ∀ U,testScore q η U≤testScore q η N) (U : RawHitTest) :
      (∫ r,η.real (q '' vertical U.carrier r) ∂fairHaar)≤
        ∫ r,η.real (q '' vertical N.carrier r) ∂fairHaar := by
    rw [printed_test_score_is_actual_integral ad,printed_test_score_is_actual_integral ad]
    exact ENNReal.toReal_mono (ne_top_of_le_ne_top (measure_ne_top η univ)
      (fair_lintegral_bounded _ (fun _=>measure_mono (subset_univ _)))) (h U)
  refine ⟨R,N,D,Z,lr,rfl,compact_mass_max ad q κ R lr,?_,?_,?_,nmax,zm,z0,?_,?_⟩
  · rw [mass]
    exact raw_distance_min ad q count κ N D eq lr.1
  · rw [mass]
    exact raw_iterated_gap_max ad q count κ N D eq lr.1
  · refine ⟨⟨N,nmax⟩,?_⟩
    rintro _ ⟨U,rfl⟩
    rw [←nmax]
    exact scoreBound best U
  · intro r hr
    exact z r hr κ Measure.AbsolutelyContinuous.rfl
  · intro η p ac
    let _ : IsProbabilityMeasure η := p
    exact ⟨largest_commonD ad q count recover κ η ac N best D eq,
      fun r hr=>z r hr η ac,scoreBound (commonD_is_best_for_AC ad q κ N best D eq η ac)⟩

#print axioms printed_missing_mass_8_4_1
end
end InvariantsUniversality.Chapter8.MissingMass
