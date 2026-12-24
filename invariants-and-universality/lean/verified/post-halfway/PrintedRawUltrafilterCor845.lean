import PrintedRawUltrafilterProbability845
import PrintedRawMissingMass841

open Set Function Filter MeasureTheory Topology
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.ClassHitTests
open InvariantsUniversality.Chapter8.MissingMass
open InvariantsUniversality.JPCube (fairHaar)
open scoped ENNReal Topology BigOperators
namespace InvariantsUniversality.Chapter8.UltrafilterRepresentation
noncomputable section

def FairCoinCommutation {Y : Type*} (u : Ultrafilter (QuotientCarrier Y)) : Prop :=
  ∀ H : Set (Tape×QuotientCarrier Y),
    {y | fairHaar (horizontal H y\{r | vertical H r∈u})=0 ∧
      fairHaar ({r | vertical H r∈u}\horizontal H y)=0}∈u

def ZeroExpectedTests (ad : RawTapeDeterminacy) {Y : Type*}
    (q : Tape→QuotientCarrier Y) (u : Ultrafilter (QuotientCarrier Y)) : Prop :=
  ∀ T : RawHitTest,(∫ r,(ultrafilterProbability ad u).real (q '' vertical T.carrier r) ∂fairHaar)=0

theorem represented_fairCoinCommutation (ad : RawTapeDeterminacy) {Y : Type*}
    (q : Tape→QuotientCarrier Y) (u : Ultrafilter (QuotientCarrier Y))
    (rep : RawRepresented q (ultrafilterProbability ad u)) : FairCoinCommutation u := by
  intro H
  let B : Set Tape := {r | vertical H r∈u}
  let H₁ : Set (Tape×QuotientCarrier Y) := {z | z.2∈vertical H z.1 ∧ z.1∉B}
  let H₂ : Set (Tape×QuotientCarrier Y) := {z | z.1∈B ∧ z.2∉vertical H z.1}
  let κ := ultrafilterProbability ad u
  have zeros (E : Set (Tape×QuotientCarrier Y))
      (h : ∀ r,κ (vertical E r)=0) : ∀ᵐ y ∂κ,fairHaar (horizontal E y)=0 := by
    have e : (∫⁻ y,fairHaar (horizontal E y) ∂κ)=0 := by
      rw [←represented_fubini ad q κ rep E]
      simp only [h,lintegral_zero]
    exact (lintegral_eq_zero_iff' (Measurable.aemeasurable
      (fun S _=>quotient_measurable ((fun y=>fairHaar (horizontal E y)) ⁻¹' S)))).mp e
  have a : ∀ᵐ y ∂κ,fairHaar (horizontal H₁ y)=0 := zeros H₁ fun r=>by
    rw [ultrafilterProbability_apply]
    apply ite_eq_right
    intro h
    have large : vertical H r∈u := mem_of_superset h fun _ p=>p.1
    have nonempty := Filter.nonempty_of_mem h
    exact nonempty.choose_spec.2 large
  have b : ∀ᵐ y ∂κ,fairHaar (horizontal H₂ y)=0 := zeros H₂ fun r=>by
    rw [ultrafilterProbability_apply]
    apply ite_eq_right
    intro h
    have small : vertical H r∉u := Ultrafilter.compl_mem_iff_notMem.mp
      (mem_of_superset h fun _ p=>p.2)
    have nonempty := Filter.nonempty_of_mem h
    exact small nonempty.choose_spec.1
  apply (ultrafilter_ae_iff ad u _).mp
  exact a.and b

theorem fairCoinCommutation_noRawHit (ad : RawTapeDeterminacy) {Y : Type*}
    (q : Tape→QuotientCarrier Y) (count : ∀ y,(q⁻¹' {y}).Countable)
    (u : Ultrafilter (QuotientCarrier Y)) (comm : FairCoinCommutation u) :
    NoRawHit q (ultrafilterProbability ad u) := by
  intro T
  let H : Set (Tape×QuotientCarrier Y) := {z | z.2∈testImage q T z.1}
  let B : Set Tape := {r | testImage q T r∈u}
  have hp := Filter.nonempty_of_mem (comm H)
  obtain ⟨y,hy⟩ := hp
  have hy₀ : fairHaar (B\horizontal H y)=0 := hy.2
  have e : fairHaar B=0 := by
    rw [←measure_sdiff_null (s:=B) (testImage_each_class_null q count T y)]
    exact hy₀
  have g : ∀ᵐ r ∂fairHaar,r∉B := ae_iff.mpr (by
    rw [show {r | ¬r∉B}=B from Set.ext (fun _=>not_not)]
    exact e)
  filter_upwards [g] with r nr
  rw [ultrafilterProbability_apply]
  exact ite_eq_right nr

theorem zeroExpectedTests_iff_noRawHit (ad : RawTapeDeterminacy) {Y : Type*}
    (q : Tape→QuotientCarrier Y) (u : Ultrafilter (QuotientCarrier Y)) :
    ZeroExpectedTests ad q u ↔ NoRawHit q (ultrafilterProbability ad u) := by
  let κ := ultrafilterProbability ad u
  have iff₀ (T : RawHitTest) : (∫ r,κ.real (q '' vertical T.carrier r) ∂fairHaar)=0 ↔
      ∀ᵐ r ∂fairHaar,κ (q '' vertical T.carrier r)=0 := by
    rw [printed_test_score_is_actual_integral ad,ENNReal.toReal_eq_zero_iff]
    have f : testScore q κ T≠∞ := ne_top_of_le_ne_top (measure_ne_top κ univ)
      (fair_lintegral_bounded _ fun _=>measure_mono (subset_univ _))
    rw [or_iff_left f]
    exact lintegral_eq_zero_iff' (rawTapeDet_aemeasurable ad fairHaar _)
  exact forall_congr' iff₀

/-- The actual ultrafilter is not assumed countably complete: its literal
probability is derived above from the local raw tape game. -/
theorem printed_zero_one_missing_mass_8_4_5 {Y : Type*} (q : Tape→QuotientCarrier Y)
    (surj : Surjective q) (count : ∀ y,(q⁻¹' {y}).Countable)
    (u : Ultrafilter (QuotientCarrier Y)) (games : MissingMassLocalGames q) :
    (RawRepresented q (ultrafilterProbability games.tape u) ↔ FairCoinCommutation u) ∧
    (RawRepresented q (ultrafilterProbability games.tape u) ↔ ZeroExpectedTests games.tape q u) := by
  let ad := games.tape
  have recover (τ : Measure (QuotientCarrier Y)) (p : IsProbabilityMeasure τ) (n : NoRawHit q τ) :
      ∃ σ : Measure (QuotientCarrier Y),RawRepresented q σ ∧ σ≤τ ∧ σ≠0 := by
    let _ : IsProbabilityMeasure τ := p
    exact printed_positive_represented_part_8_4_4 q surj count τ n
      (rawTapeDet_trace ad q) (games.sparse τ p) (games.lottery τ p)
  have suff (h : NoRawHit q (ultrafilterProbability ad u)) :
      RawRepresented q (ultrafilterProbability ad u) :=
    representable_of_noHit q (rawTrace_of_tape_game ad q) recover _ h
  constructor
  · exact ⟨represented_fairCoinCommutation ad q u,
      fun h=>suff (fairCoinCommutation_noRawHit ad q count u h)⟩
  · exact ⟨fun h=>(zeroExpectedTests_iff_noRawHit ad q u).mpr (represented_raw_tests_null ad q count _ h),
      fun h=>suff ((zeroExpectedTests_iff_noRawHit ad q u).mp h)⟩

#print axioms printed_zero_one_missing_mass_8_4_5
end
end InvariantsUniversality.Chapter8.UltrafilterRepresentation
