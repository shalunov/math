import IUPrintedConcreteSharedSplitFiniteStock
import IUPrintedConcretePrivateSplitScoresStock
import IUPrintedConcreteLiteralFreshClassTrialsStock
import IUPrintedConcreteLiteralExistingClassStock
import IUPrintedConcreteCorpusPairPayloadSectionsStock
import IUPrintedPairedMatchingTopologyStock

universe u v
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 3600000
local instance : TopologicalSpace (Equiv.Perm ℕ) := InvariantsUniversality.PolishPermutation.permTopology

structure PrintedOrdinalPairTests {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (I : Type v) where
  test : ∀ (_ : I) (k : Rank a) (P : PairWindowSpec), ℕ→Set (P.ExactPairChart S k)
  testOpen : ∀ i k P n,IsOpen (test i k P n)
  testDense : ∀ i k P n,Dense (test i k P n)

def PrintedOrdinalPairTests.asFamily {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {S : PrintedSchedule L a} {I : Type v} [Countable I] [Countable (Rank a)]
    (A : PrintedOrdinalPairTests S I) : PrintedPairOpenFamily.{u,max v (u+1)} S where
  index := I×Rank a×PairWindowSpec×ℕ
  countable := inferInstance
  pattern x := x.2.2.1
  split x := x.2.1
  test x := A.test x.1 x.2.1 x.2.2.1 x.2.2.2
  testOpen x := A.testOpen x.1 x.2.1 x.2.2.1 x.2.2.2
  testDense x := A.testDense x.1 x.2.1 x.2.2.1 x.2.2.2

def PrintedPairedCorpusMatching {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) [Countable (Rank a)]
    {I : Type v} [Countable I] : Prop :=
  ∀ (tests : PrintedOrdinalPairTests S I) (tag : Rank a↪ℕ)
      (alphabet : PrintedAlphabetEnumerators (printedDiagramSpec S))
      (Q : PrintedBottomWordCode) (B : List ℕ→Bool),
    (∀ p m n w,m∈printedLookupCylinderPartition p→Q.encode m n w∈printedLookupPool p)→
    ((tests.asFamily).payloadRequest hc).Supports Q→
    (∀ i p k,PrintedTrialLegal p→∃ n∈printedLookupCylinderPartition i,k≤n ∧
      ∀ t∈p,B (printedTrialEval n t.1)=t.2)→
    (∀ r l (w w' : PrintedRestrictionCode),w≠w'→∃ n,B (printedLookupKey tag r (n::l) w)≠
      B (printedLookupKey tag r (n::l) w'))→
    let C := printedConcreteMasterCorpus S hc tag alphabet Q (fun r l w=>B (printedLookupKey tag r l w))
    ∀ i k x y, Prefix (printedDiagramSpec S) k.1 x y→
      ¬ rosterEq (printedDiagramSpec S) x y k→
      ∃ (P : PairWindowSpec) (F : Bool→RawReindexing (printedDiagramSpec S))
          (d : P.ExactPairChart S k) (e : Bool→RawReindexing (printedDiagramSpec S)),
        P.privatePart=printedPhysicalSplitPrivate (printedDiagramSpec S) x y k ∧
        P.PhysicalPairCompatible S k (fun b=>(F b).map (if b then C y else C x)) ∧
        (∀ n,d∈tests.test i k P n) ∧
        ∀ b,P.exactChartDiagram S k b d=(e b).map ((F b).map (if b then C y else C x))


/-- The same corpus chosen to perform the simultaneous unary tests also
has all its exact paired portions movable into the prescribed binary tests.
No new corpus or payload dictionary is chosen for a pair. -/
theorem printedPairedCorpusMatching_of_widthTwo {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) [Countable (Rank a)]
    {I : Type v} [Countable I] (gap : PrintedWidthTwo (L:=L) a) :
    PrintedPairedCorpusMatching S hc (I:=I) := by
  intro tests tag alphabet Q A hPool hQ hLookup hTrace C i k x y hP hDiff
  let score := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
  have trace : ∀ r l (B B' : PrintedRestrictionCode),B≠B'→∃ n,score r (n::l) B≠score r (n::l) B' := hTrace
  let parts := printedLookupCylinderPartition
  obtain ⟨P,F,R⟩ := printedConcreteCorpus_pair_readback_at_any_split S hc tag alphabet Q score trace gap k x y hP hDiff
  let X := fun b : Bool=>(F b).map (C (if b then y else x))
  let z := fun b : Bool=>(F b).map (if b then C y else C x)
  let U := tests.test i k P
  have eX : X=z := by funext b;cases b <;> rfl
  have hX : P.PhysicalPairCompatible S k X := eX.symm ▸ R.compatible
  have hPoints : P.PointOwnersDistinct S k X := eX.symm ▸ R.points
  have hOpen : ∀ n,IsOpen (U n) := tests.testOpen i k P
  have hP₀ : ∀ word : List Bool,∃ part,∀ m∈parts part,∀ n z,
      Q.encode m n z∈printedFiniteWordCylinder word := by
    intro word
    obtain ⟨j,hj⟩ := printedLookupPool_refines_every_open _ (printedFiniteWordCylinder_open word)
      (printedFiniteWordCylinder_nonempty word)
    exact ⟨j,fun m hm n z=>hj (hPool j m n z hm)⟩
  have hSections (n : ℕ) (B : PrintedFiniteTypedPacket (a:=a))
      (A : Finset (PrintedRawPairSource (a:=a))) :
      Dense ((fun q=>(P.selectedPayloadSplit S k A).symm
        (((P.selectedPayloadSplit S k A)
          (PrintedActualOldPathSeed.temporaryChart (B:=B.1) (z:=X))).1,q)) ⁻¹' U n) :=
    (tests.asFamily).concreteCorpus_temporaryPayloadSection hc tag alphabet Q score hQ
      (i,k,P,n) (fun b=>if b then y else x) F gap B.1 hX hPoints A
  have primitive : SharedSplitFinitePrimitive (S:=S) (P:=P) (k:=k) X :=
    R.normalized_sharedSplit_finite_trial gap hTrace hP parts hLookup hP₀
  have hOrd {B : TypedPairFinitePackets a} {V : Set (P.ExactPairChart S k)}
      (P₀ : PrintedPairedChronologicalBlueprint S P k X B V) :
      P₀.LiteralOrdinaryTrials := by
    apply R.normalized_ordinaryTrials_of_split gap hP hTrace parts hLookup hP₀ P₀
    · intro _ C J _ hj hE _
      exact P₀.sharedSplit_provides_scores gap hX primitive C J hj hE
    · intro _ C b j m hm _ _
      exact R.normalized_privateSplit_provides_scores hTrace hP parts hLookup hP₀ P₀ C b j m hm
  have hFresh {B : TypedPairFinitePackets a} {V : Set (P.ExactPairChart S k)}
      (P₀ : PrintedPairedChronologicalBlueprint S P k X B V) :
      P₀.LiteralFreshClassTrials := by
    let FRESH (Z : Bool→Diagram (printedDiagramSpec S)) := ∀ C : PrintedPairedChronologicalBlueprint S P k Z B V,
      C.LiteralFreshClassTrials
    have H : FRESH z := fun C=>R.literalFreshClassTrials parts A hLookup hTrace gap hP C
    exact (Eq.mpr (congrArg FRESH eX) H) P₀
  have hExisting {B : TypedPairFinitePackets a} {V : Set (P.ExactPairChart S k)}
      (P₀ : PrintedPairedChronologicalBlueprint S P k X B V) :
      P₀.LiteralExistingClassTrials := by
    let EXIST (Z : Bool→Diagram (printedDiagramSpec S)) := ∀ C : PrintedPairedChronologicalBlueprint S P k Z B V,
      C.LiteralExistingClassTrials
    have H : EXIST z := R.literalExistingClassTrials parts A hLookup hTrace gap hP B V
    exact (Eq.mpr (congrArg EXIST eX) H) P₀
  have H : PrintedPairedMatchingHypotheses (S:=S) (P:=P) (k:=k) X U :=
    ⟨hX,hPoints,hSections,fun _ _ P₀=>⟨hOrd P₀,hFresh P₀,hExisting P₀⟩⟩
  obtain ⟨G,hD,_,hMeet⟩ := H.denseGdelta hc gap hOpen (⋂ n,U n) Subset.rfl
  let e : FiniteIndexMatching := ⟨∅,by simp,by simp⟩
  let empty : TypedPairFinitePackets a :=
    ⟨fun _ _=>e,fun _=>e,fun _ _=>e,fun _ _=>e,fun _ _ _ _=>e,
      fun _ _=>e,fun _ _ _=>e,fun _ _ _=>e⟩
  let _ : Nonempty (P.PolishMatchingCarrier S k) := ⟨(empty.installedMotion P S gap k).toPolish⟩
  obtain ⟨f,hf⟩ := hD.nonempty
  obtain ⟨d,hReads,hd⟩ := hMeet f hf
  exact ⟨P,F,d,fun b=>f.toMotion.side b,R.privateExact,R.compatible,mem_iInter.mp hd,
    fun b=>(hReads b).trans (congrArg (f.toMotion.side b).map (congrFun eX b))⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedPairedCorpusMatching_of_widthTwo
