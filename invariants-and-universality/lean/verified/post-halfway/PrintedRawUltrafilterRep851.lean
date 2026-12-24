import PrintedRawUltrafilterCor845

open Set Function Filter MeasureTheory Topology
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.ClassHitTests
open InvariantsUniversality.Chapter8.MissingMass
open InvariantsUniversality.JPCube (fairHaar)
open scoped ENNReal Topology BigOperators
namespace InvariantsUniversality.Chapter8.UltrafilterRepresentation
noncomputable section

theorem printed_representation_8_5_1 {Y : Type*} (q : Tape→QuotientCarrier Y)
    (surj : Surjective q) (count : ∀ y,(q⁻¹' {y}).Countable)
    (u : Ultrafilter (QuotientCarrier Y)) (games : MissingMassLocalGames q) :
    FairCoinCommutation u ↔ ∃ ρ : Measure Tape,IsProbabilityMeasure ρ ∧
      ∀ A : Set (QuotientCarrier Y),ρ.completion (q⁻¹' A)=ultrafilterIndicator u A := by
  let κ := ultrafilterProbability games.tape u
  have trace := rawTrace_of_tape_game games.tape q
  rw [←(printed_zero_one_missing_mass_8_4_5 q surj count u games).1]
  constructor
  · rintro ⟨ρ,f,e⟩
    let _ : IsFiniteMeasure ρ := f
    have mass : ρ univ=1 := by
      rw [←preimage_univ (f:=q),←rawPush_apply q trace ρ,e,measure_univ]
    refine ⟨ρ,⟨mass⟩,fun A=>?_⟩
    change ρ (q⁻¹' A)=ultrafilterIndicator u A
    rw [←rawPush_apply q trace ρ,e,ultrafilterProbability_apply]
  · rintro ⟨ρ,p,h⟩
    let _ : IsProbabilityMeasure ρ := p
    refine ⟨ρ,inferInstance,?_⟩
    ext1 A _
    have ha : ρ (q⁻¹' A)=ultrafilterIndicator u A := h A
    rw [rawPush_apply q trace ρ,ha,ultrafilterProbability_apply]

#print axioms printed_representation_8_5_1
end
end InvariantsUniversality.Chapter8.UltrafilterRepresentation
