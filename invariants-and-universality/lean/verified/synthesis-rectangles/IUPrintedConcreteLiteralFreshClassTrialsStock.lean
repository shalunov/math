import IUPrintedConcreteFreshFirstRoleStock
import IUPrintedConcreteLiteralFreshExtraTrialStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 180000

namespace PrintedConcretePairReadback

variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {hc : Countable (Rank a)} {tag : Rank a↪ℕ}
    {E : PrintedAlphabetEnumerators (printedDiagramSpec S)} {Q : PrintedBottomWordCode}
    {k : Rank a} {x y : Diagram (printedDiagramSpec S)} {P : PairWindowSpec}
    {F : Bool→RawReindexing (printedDiagramSpec S)}

/-- Both genuine new-class inputs to the literal chronological driver,
on the same normalized concrete corpus and actual source parents. -/
theorem literalFreshClassTrials
    (parts : ℕ→Set ℕ) (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈parts i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (R : PrintedConcretePairReadback S hc tag E Q
      (fun r l B=>A (printedLookupKey tag r l B)) k x y P F)
    (hT : ∀ r l (p q : PrintedRestrictionCode),p≠q→∃ n,
      A (printedLookupKey tag r (n::l) p)≠A (printedLookupKey tag r (n::l) q))
    (gap : PrintedWidthTwo (L:=L) a) (hP : Prefix (printedDiagramSpec S) k.1 x y)
    {B : TypedPairFinitePackets a} {U : Set (P.ExactPairChart S k)}
    (T : let C := printedConcreteMasterCorpus S hc tag E Q (fun r l B=>A (printedLookupKey tag r l B))
      PrintedPairedChronologicalBlueprint S P k (fun b=>(F b).map (if b then C y else C x)) B U) :
    T.LiteralFreshClassTrials := by
  constructor
  · intro n G r hr _ _ b J _ _ _
    let w := T.sourceParent G b r J
    let K := (P.classDigitRaw S k r hr b J).1
    refine R.concreteFirstClassRole parts A hA hT gap hP r hr b w K
      (G.packet.firstClasses ((scheduleNode S r).physicalParentCode w) K.1).domain
      (T.active n.1) (G.pick b) ?_
    intro j hj hCommon
    let M := G.packet.installedMotion P S gap k
    have hp := G.placed b k j hj G.packet (fun _=>Finset.Subset.refl _)
    change (M.side b).perm k (G.pick b k j)=j at hp
    apply (M.split b (G.pick b k j)).1
    rwa [hp]
  · intro n G q r hq hr h b hb _ _ J _ _
    exact R.literalFreshExtraTrial parts A hA gap q r hq hr h b hb (T.sourceParent G b r J) G 0

end PrintedConcretePairReadback
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedConcretePairReadback.literalFreshClassTrials
