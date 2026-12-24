import IUPrintedConcretePairPortTransportStock

universe u
namespace InvariantsUniversality.Chapter4.Interval

open Set Function Ordinal Order
open scoped Classical
noncomputable section

namespace PrintedConcretePairReadback

variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {hc : Countable (Rank a)} {tag : Rank a ↪ ℕ}
    {E : PrintedAlphabetEnumerators (printedDiagramSpec S)} {Q : PrintedBottomWordCode}
    {T : Rank a → List ℕ → PrintedRestrictionCode → Bool} {k : Rank a}
    {x y : Diagram (printedDiagramSpec S)} {P : PairWindowSpec}
    {F : Bool → RawReindexing (printedDiagramSpec S)}

/-- Shape equality itself forces a matched physical parent at the split.
Base and limit vertices have no parent; at an addressed successor,
the lower match is the one already aligned by the prefix readback. -/
theorem splitOwners_of_original_vertexEq
    (R : PrintedConcretePairReadback S hc tag E Q T k x y P F) (i j : ℕ)
    (hE : vertexEq (printedDiagramSpec S) (printedConcreteMasterCorpus S hc tag E Q T x)
      (printedConcreteMasterCorpus S hc tag E Q T y) k
      (((F false).perm k).symm i) (((F true).perm k).symm j)) :
    P.vertexOwner S k k false i = P.vertexOwner S k k true j := by
  let D := printedDiagramSpec S
  let C := printedConcreteMasterCorpus S hc tag E Q T
  let v := ((F false).perm k).symm i
  let w := ((F true).perm k).symm j
  apply (R.splitOwner i j ?_).mpr hE
  have noParent (hp : parentSpec (D.shape k)=none) :
      (actualPairRankPosition S P k k false i).1=(actualPairRankPosition S P k k true j).1 :=
    (scheduleNode S k).physicalParent_eq_of_unaddressed
      (((printedDiagramAddressData S).nodeParent k).symm.trans hp) _ _
  cases hshape : D.shape k with
  | base _ => exact noParent (by rw [hshape]; rfl)
  | limit _ _ _ => exact noParent (by rw [hshape]; rfl)
  | @successor s hs p =>
    cases p with
    | none => exact noParent (by rw [hshape]; rfl)
    | some q =>
      have hp : parentSpec (D.shape k)=some q := by rw [hshape]; rfl
      have hPar : vertexEq D (C x) (C y) q.rank.1 (q.parent v) (q.parent w) :=
        ((vertexEq_shapeCast D (C x) (C y) k _ hshape v w).mp hE).2
      obtain ⟨M,hM⟩ := R.prior
      have hMate := (M.matchesValue q.rank.1 q.rank.2 (q.parent v) (q.parent w)).mp hPar
      have hL := (F false).parent k q hp v
      have hR := (F true).parent k q hp w
      dsimp only [v,w] at hL hR
      rw [Equiv.apply_symm_apply] at hL hR
      apply (scheduleNode S k).physicalParentCode.injective
      rw [actualPairRankPosition_parent S P k k false q hp,
        actualPairRankPosition_parent S P k k true q hp,hL,hR]
      exact (hM q.rank.1 q.rank.2 (q.parent v)).trans
        (congrArg ((F true).perm q.rank.1) hMate.symm)

theorem sharedSplitDigit_of_original_vertexEq
    (R : PrintedConcretePairReadback S hc tag E Q T k x y P F) (i j : ℕ)
    (hE : vertexEq (printedDiagramSpec S) (printedConcreteMasterCorpus S hc tag E Q T x)
      (printedConcreteMasterCorpus S hc tag E Q T y) k
      (((F false).perm k).symm i) (((F true).perm k).symm j)) :
    (actualPairRankPosition S P k k false i).1=(actualPairRankPosition S P k k true j).1 ∧
      ∃ n, (P.splitDigitRaw S k false i).1=.inl n ∧ (P.splitDigitRaw S k true j).1=.inl n := by
  obtain ⟨hPar,hDigit⟩ := (P.vertexOwner_atSplit_cross S k i j).mp
    (R.splitOwners_of_original_vertexEq i j hE)
  exact ⟨hPar,(splitChildOwner_shared _ _).mp hDigit⟩

end PrintedConcretePairReadback
end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.PrintedConcretePairReadback.splitOwners_of_original_vertexEq
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedConcretePairReadback.sharedSplitDigit_of_original_vertexEq
