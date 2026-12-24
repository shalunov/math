import IUPrintedPairColoredCopiesFromAugmentationStock
import IUPrintedCorpusReadbackExactOccursStock
import IUPrintedPairTypeSplitRosterStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Ordinal Set Function Order
open Chapter4.FiberTests
open scoped Classical
noncomputable section

theorem PairWindowSpec.eq_of_flags (P Q : PairWindowSpec)
    (h : P.privatePart=Q.privatePart) (e : P.occurs=Q.occurs) : P=Q := by
  cases P
  cases Q
  cases h
  cases e
  rfl

/-- The printed terminal type: incomparable rosters give I; all
strict inclusions give G, with no successor or extra test. -/
def printedTerminalPairType {a : Ordinal.{u}} (D : DiagramSpec a) (k : Rank a)
    (x y : Diagram D) : PrintedPairColorType :=
  if (¬∀ i,∃ j,vertexEq D x y k i j) ∧ (¬∀ j,∃ i,vertexEq D x y k i j)
  then .incomparable else .good

theorem printedConcreteCorpus_terminal_pair_typed
    {a : Ordinal.{u}} (M : InstantiatedPrintedIntervalTheorem a) (hc : Countable (Rank a))
    (tag : Rank a↪ℕ) (E : PrintedAlphabetEnumerators (printedDiagramSpec M.schedule))
    (Q : PrintedBottomWordCode) (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (hT : ∀ r l (B B' : PrintedRestrictionCode), B≠B'→∃ n,T r (n::l) B≠T r (n::l) B')
    (k : Rank a) (hTop : ¬k.1+1<a) (x y : ActualDiagram M)
    (hP : ActualPrefix M k.1 x y)
    (hDiff : ¬rosterEq (printedDiagramSpec M.schedule) x y k) :
    let D := printedDiagramSpec M.schedule
    let ty := printedTerminalPairType D k x y
    ∃ (P : PairWindowSpec) (F : Bool→RawReindexing D),
      (P=ty.canonicalWindow (k.1+1<a) ∨ P=(ty.canonicalWindow (k.1+1<a)).reverseSides) ∧
      PrintedConcretePairReadback M.schedule hc tag E Q T k x y P F := by
  let D := printedDiagramSpec M.schedule
  let gap := printedWidthTwo_of_ladder_spacing M.spacing
  have ht (r : Rank a) : r.1≤k.1 := by
    by_contra hn
    apply hTop
    have hLe : k.1+1≤r.1 := by rw [←Order.succ_eq_add_one]; exact Order.succ_le_of_lt (lt_of_not_ge hn)
    exact hLe.trans_lt r.2
  obtain ⟨P,F,hOccurs,R⟩ :=
    printedConcreteCorpus_pair_readback_at_terminal_split_exact_occurs M.schedule hc tag E Q T hT
      gap k ht x y hP hDiff
  have hL : P.privatePart false=false ↔ ∀ i,∃ j,vertexEq D x y k i j := by
    rw [R.privateExact]
    exact printedPhysicalSplitPrivate_false_eq_iff_roster_subset D x y k hP
  have hR : P.privatePart true=false ↔ ∀ j,∃ i,vertexEq D x y k i j := by
    rw [R.privateExact]
    exact printedPhysicalSplitPrivate_true_eq_iff_roster_subset D M.L hc x y k hP
  have typed : printedTerminalPairType D k x y =
      if P.privatePart false=true ∧ P.privatePart true=true then .incomparable else .good := by
    unfold printedTerminalPairType
    rw [←hL,←hR]
    simp only [Bool.not_eq_false]
  have occ (ty : PrintedPairColorType) : (ty.canonicalWindow (k.1+1<a)).occurs=(·=.twoSided) := by
    funext K
    apply propext
    simp [PrintedPairColorType.canonicalWindow,hTop]
  have occRev (ty : PrintedPairColorType) :
      ((ty.canonicalWindow (k.1+1<a)).reverseSides).occurs=(·=.twoSided) := by
    funext K
    apply propext
    change (ty.canonicalWindow (k.1+1<a)).occurs K.op ↔ K=.twoSided
    rw [occ ty]
    cases K <;> decide
  refine ⟨P,F,?_,R⟩
  rw [typed]
  cases hl : P.privatePart false <;> cases hr : P.privatePart true
  · exact False.elim (by simpa [hl,hr] using P.distinct)
  · left
    refine P.eq_of_flags _ (funext fun b=>?_ ) (hOccurs.trans (occ _).symm)
    cases b <;> simp [hl,hr,PrintedPairColorType.canonicalWindow]
  · right
    refine P.eq_of_flags _ (funext fun b=>?_ ) (hOccurs.trans (occRev _).symm)
    cases b <;> simp [hl,hr,PrintedPairColorType.canonicalWindow,PairWindowSpec.reverseSides]
  · left
    refine P.eq_of_flags _ (funext fun b=>?_ ) (hOccurs.trans (occ _).symm)
    cases b <;> simp [hl,hr,PrintedPairColorType.canonicalWindow]

/-- No marker is needed when there is never a next rank. This
instantiates the exact same augmentation interface by the identity
at height one, rather than merely supplying a different model. -/
def printedPairPhysicalAugmentation_at_one
    (M : InstantiatedPrintedIntervalTheorem (1 : Ordinal.{u}))
    (hc : Countable (Rank (1 : Ordinal.{u}))) :
    PrintedPairPhysicalAugmentation M hc (printedTerminalPairType (printedDiagramSpec M.schedule)) where
  map := id
  measurable_map := measurable_id
  continuousOn_map := continuous_id.continuousOn
  injective_map := injective_id
  mapsTo_generic := mapsTo_id _
  preserves_prefix := fun _ _ _ _=>Iff.rfl
  normalized_type tag E Q T hT k x y hP hDiff :=
    printedConcreteCorpus_terminal_pair_typed M hc tag E Q T hT k
      (fun h => (not_lt_of_ge (show 1≤k.1+1 from le_add_self) h)) x y hP hDiff

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedPairPhysicalAugmentation_at_one
