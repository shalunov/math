import IUGregoryActualPrintedFirstJumpCompleteSource
import IUGregoryActualPrintedInjectiveNecessity
import IUGregoryStrictActualROIndependentProduct

namespace InvariantsUniversality.GregoryFragment
open Set Function MeasureTheory EastonGround
open InvariantsUniversality.GregoryCollapse InvariantsUniversality.HomogeneousHost
open InvariantsUniversality.GregoryPairs
open scoped Classical
universe pinAllX pinAllB pinAllQ pinAllP

/-- Small actual collapses suffice for the reverse implication, but
the resulting arrow recovers the genuine pin for every independent
complete-Boolean product, also at arbitrary Lean universe levels.
No universe coercion or extra admissible assumption is used. -/
theorem actual_printedFirstJump_small_pin_recovers_arbitrary_pin
    {X : Type pinAllX} [MeasurableSpace X] [StandardBorelSpace X]
    (F : Setoid X) (mF : MeasurableSet {p : X×X | F.r p.1 p.2})
    (h : PrintedInjectiveFirstJumpReduction F ∧ PrintedFirstJumpGroundPinned F)
    {B : Type pinAllB} {Q : Type pinAllQ}
    [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra Q] [Nontrivial B]
    (C : HostBorelCoding X) (P : IndependentBooleanProduct B B Q) :
    HostBooleanPinnedOn C P F.r univ := by
  have arrow := (printed_firstJump_equivalences_actual F mF).1.mpr h
  exact (actual_printedInjective_firstJump_arrow_necessity
    (HostBorelCoding.make ValueList) C F mF arrow P).2

/-- The printed joint clause also recovers original-code pinning
for every literal nonempty ordinary forcing preorder at any universe.
The two copies are the canonical independent images in the regular
opens of the original product, not separately chosen abstract names. -/
theorem actual_printedFirstJump_small_pin_recovers_arbitrary_ordinary_pin
    {X : Type pinAllX} [MeasurableSpace X] [StandardBorelSpace X]
    (F : Setoid X) (mF : MeasurableSet {p : X×X | F.r p.1 p.2})
    (h : PrintedInjectiveFirstJumpReduction F ∧ PrintedFirstJumpGroundPinned F)
    (P : Type pinAllP) [Preorder P] [Nonempty P] (C : HostBorelCoding X) :
    HostBooleanPinnedOn C (actualPosetROIndependentProduct P P) F.r univ := by
  let p : P := Classical.choice inferInstance
  have notFalse : condition p ≠ (⊥ : PosetRO P) := condition_nonzero_explicit p
  let : Nontrivial (PosetRO P) := nontrivial_of_ne _ _ notFalse
  exact actual_printedFirstJump_small_pin_recovers_arbitrary_pin F mF h C
    (actualPosetROIndependentProduct P P)

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.actual_printedFirstJump_small_pin_recovers_arbitrary_pin
#print axioms InvariantsUniversality.GregoryFragment.actual_printedFirstJump_small_pin_recovers_arbitrary_ordinary_pin
