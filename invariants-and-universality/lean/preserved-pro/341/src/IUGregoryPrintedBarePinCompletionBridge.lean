import IUGregoryOriginalBorelPinsCompletionComparison

namespace InvariantsUniversality.GregoryFragment
open Set Function MeasureTheory EastonGround
open InvariantsUniversality.HomogeneousHost InvariantsUniversality.GregoryCollapse
open scoped Classical
universe actualPrintedArrowX printedLiteralPinX

/-- Pinning formulated on the original host coding and the actual
two embeddings of an independent complete Boolean product. -/
def PrintedFirstJumpGroundPinned {X : Type actualPrintedArrowX}
    [MeasurableSpace X] (F : Setoid X) : Prop :=
  ∀ (C : HostBorelCoding X) (B Q : Type)
    [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra Q] [Nontrivial B]
    (P : IndependentBooleanProduct B B Q),HostBooleanPinnedOn C P F.r univ

/-- Pinning stated using ordinary literal products of forcing
preorders. Each side is the canonical RO completion, and both
interpretations use the original Borel code. Nothing is assumed
about a larger ambient Boolean algebra. -/
def PrintedFirstJumpLiteralPosetPinned {X : Type printedLiteralPinX} [MeasurableSpace X]
    (F : Setoid X) : Prop :=
  ∀ (P : Type) [Preorder P] [Nonempty P] (C : HostBorelCoding X),
    HostBooleanPinnedOn C (actualPosetROIndependentProduct P P) F.r univ

theorem printedFirstJumpGroundPinned_to_literalPoset
    {X : Type printedLiteralPinX} [MeasurableSpace X] {F : Setoid X}
    (h : PrintedFirstJumpGroundPinned F) : PrintedFirstJumpLiteralPosetPinned F := by
  intro P _ hP C
  let p : P := Classical.choice hP
  have notFalse : condition p≠(⊥ : PosetRO P) := condition_nonzero_explicit p
  let : Nontrivial (PosetRO P) := nontrivial_of_ne _ _ notFalse
  exact h C _ _ (actualPosetROIndependentProduct P P)

/-- For bare pinning in these exact fixed universes, a particular
arrow, reduction, classification, or Γ theorem is not needed.
Each arbitrary abstract product is compared with the actual
ordinary product of the old nonzero conditions. -/
theorem printedFirstJumpBareGroundPinned_iff_literalPoset
    {X : Type printedLiteralPinX} [MeasurableSpace X] {F : Setoid X} :
    PrintedFirstJumpGroundPinned F ↔ PrintedFirstJumpLiteralPosetPinned F := by
  constructor
  · exact printedFirstJumpGroundPinned_to_literalPoset
  · intro h K B Q _ _ _ H
    let : Nonempty (PositiveBoolCondition B) := ⟨⟨⊤,top_ne_bot⟩⟩
    exact (hostBooleanPinnedOn_iff_literalPositiveProduct K H F.r univ).mpr
      (h (PositiveBoolCondition B) K)

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.printedFirstJumpBareGroundPinned_iff_literalPoset
