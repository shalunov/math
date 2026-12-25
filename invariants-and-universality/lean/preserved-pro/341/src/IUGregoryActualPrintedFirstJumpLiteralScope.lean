import IUGregoryActualPrintedFirstJumpAllForcingUniverses
import IUGregoryActualPrintedFirstJumpEmptyCountableSetScope

namespace InvariantsUniversality.GregoryFragment
open Set Function MeasureTheory
open InvariantsUniversality.HomogeneousHost InvariantsUniversality.GregoryPairs
open scoped Classical
universe gregoryPrintedLiteralX

/-- The printed countable sets may be empty: a Bool tag is the empty
option and otherwise the original sequence gives the actual range. -/
abbrev PrintedLiteralCountableRangeAntichain {X : Type gregoryPrintedLiteralX}
    [MeasurableSpace X] (F : Setoid X) : Prop :=
  ∃ f : X→Bool×ValueList, Measurable f ∧
    (∀ x y, F.r x y ↔ printedOptionalCountableRange (f x) = printedOptionalCountableRange (f y)) ∧
    (∀ x y, printedOptionalCountableRange (f x) ⊆ printedOptionalCountableRange (f y) → F.r x y)

/-- The actual three-clause result with the optional empty range.
The accompanying arbitrary-universe theorem for the joint reduction
and pinning clause, and its literal ordinary-product specialization,
are part of the same source package. The ordered read theorem still
uses one common homogeneous Borel domain for all reads. -/
theorem printed_firstJump_equivalences_actual_literal_scope
    {X : Type gregoryPrintedLiteralX} [MeasurableSpace X] [StandardBorelSpace X]
    (F : Setoid X) (mF : MeasurableSet {p : X×X | F.r p.1 p.2}) :
    (BorelHostArrow injectiveFirstJumpSetoid F ↔
      PrintedInjectiveFirstJumpReduction F ∧ PrintedFirstJumpGroundPinned F) ∧
    ((PrintedInjectiveFirstJumpReduction F ∧ PrintedFirstJumpGroundPinned F) ↔
      PrintedLiteralCountableRangeAntichain F) := by
  have actual := printed_firstJump_equivalences_actual F mF
  exact ⟨actual.1, actual.2.trans (printedFirstJump_antichain_iff_allowing_empty_range F)⟩

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.printed_firstJump_equivalences_actual_literal_scope
