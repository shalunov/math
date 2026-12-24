import IUPrintedPairedCorpusMatchingStock
import IUPrintedActualMasterOuterJoinStock
import IUPrintedJointParameterizedPrefixCopyDedupStock
import IUPrintedPairReverseAndOuterStock
import IUPrintedLeastGenericCuts
import IUInstantiatedPrintedIntervalTheorem

universe u v
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option linter.style.haveILetI false

def PrintedCorpusPreparationForMain {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) [Countable (Rank a)]
    {I : Type v} [Countable I] : Prop :=
  ∀ (single : PrintedSingleOpenFamily S) (pair : PrintedOrdinalPairTests S I)
    (_gap : PrintedWidthTwo (L:=L) a)
    (O : Set (Diagram (printedDiagramSpec S))), IsOpen O→O.Nonempty→
    let D := printedDiagramSpec S
    ∃ (tag : Rank a↪ℕ) (alphabet : PrintedAlphabetEnumerators D)
        (Q : PrintedBottomWordCode) (B : List ℕ→Bool)
        (R : Diagram D×PrintedCantor→RawReindexing D),
      let C := printedConcreteMasterCorpus S hc tag alphabet Q (fun r ℓ w=>B (printedLookupKey tag r ℓ w))
      let H (p : Diagram D×PrintedCantor) := (R p).map (C p.1)
      (∀ p m n w,m∈printedLookupCylinderPartition p→Q.encode m n w∈printedLookupPool p) ∧
      ((pair.asFamily).payloadRequest hc).Supports Q ∧
      (∀ i p k,PrintedTrialLegal p→∃ n∈printedLookupCylinderPartition i,k≤n ∧
        ∀ t∈p,B (printedTrialEval n t.1)=t.2) ∧
      (∀ r ℓ (w w' : PrintedRestrictionCode),w≠w'→
        ∃ n,B (printedLookupKey tag r (n::ℓ) w)≠B (printedLookupKey tag r (n::ℓ) w')) ∧
      Measurable H ∧ ContinuousOn H {p | p.1∈printedGenericDiagrams D} ∧ Injective H ∧
      (∀ p,H p∈O ∩ printedGenericDiagrams D ∧ ∀ n,H p∈single.test n) ∧
      ∀ j p q,Prefix D j (H p) (H q)↔Prefix D j p.1 q.1

theorem denseOpenTestsBelowResidual {X : Type*} [TopologicalSpace X] [BaireSpace X]
    {C : Set X} (hC : C∈residual X) :
    ∃ O : ℕ→Set X,(∀ n,IsOpen (O n)) ∧ (∀ n,Dense (O n)) ∧
      ∀ x,(∀ n,x∈O n)→x∈C := by
  obtain ⟨G,hSG,hG,hD⟩ := mem_residual.mp hC
  obtain ⟨O,hO,e⟩ := hG.eq_iInter_nat
  have hg (n : ℕ) : G⊆O n := by
    rw [e]
    exact iInter_subset _ n
  exact ⟨O,hO,fun n=>hD.mono (hg n),fun x hx=>hSG (e.symm ▸ mem_iInter.mpr hx)⟩

theorem printedLeastFailedComparisonRank {a : Ordinal.{u}} (D : DiagramSpec a)
    (j : Ordinal.{u}) (x y : Diagram D) (h : ¬ Prefix D j x y) :
    ∃ k : Rank a,k.1<j ∧ Prefix D k.1 x y ∧ ¬ rosterEq D x y k := by
  let F := {k : Rank a| k.1<j ∧ ¬ rosterEq D x y k}
  have hF : F.Nonempty := by
    by_contra hn
    apply h
    intro r hr
    by_contra hh
    exact hn ⟨r,hr,hh⟩
  obtain ⟨k,hk,hMin⟩ := (wellFounded_lt (α:=Ordinal.{u})).has_min
    ((fun r : Rank a=>r.1) '' F) (hF.image _)
  obtain ⟨k',hk',rfl⟩ := hk
  refine ⟨k',hk'.1,fun r hr=>?_,hk'.2⟩
  by_contra h'
  exact hMin r.1 ⟨r,⟨hr.trans hk'.1,h'⟩,rfl⟩ hr

set_option maxHeartbeats 3300000 in
theorem printedSimultaneousMain_from_exact_matchers
    {L : LadderSystem.{u}} {a : Ordinal.{u}} [Countable (Rank a)]
    (S : PrintedSchedule L a) (ha : 0<a) (gap : PrintedWidthTwo (L:=L) a)
    {I : Type v} [Countable I]
    (E : I→Diagram (printedDiagramSpec S)→Diagram (printedDiagramSpec S)→Prop)
    (hE : ∀ i,Equivalence (E i))
    (hExt : ∀ i {x y},Prefix (printedDiagramSpec S) a x y→E i x y)
    (hB : ∀ i (X : Type (u+1)) [TopologicalSpace X] [PolishSpace X]
      (l r : X→Diagram (printedDiagramSpec S)), Continuous l→Continuous r→
      BaireMeasurableSet {d | E i (l d) (r d)})
    (V : Set (Diagram (printedDiagramSpec S))) (hV : BaireMeasurableSet V) (hNV : Vᶜ∉residual _)
    (hMiddle : ∀ (k : Rank a) (U : CommonMiddleWindow),U.ReindexesAllResidualTests S k)
    (hCorpus : PrintedPairedCorpusMatching S (inferInstance : Countable (Rank a)) (I:=I))
    (hPrepare : PrintedCorpusPreparationForMain S (inferInstance : Countable (Rank a)) (I:=I)) :
    let D := printedDiagramSpec S
    ∃ (j : I→Ordinal.{u}),
      (∀ i,j i≤a ∧ PrintedGenericCut D (E i) (j i) ∧ ∀ t<j i,¬PrintedGenericCut D (E i) t) ∧
      ∃ H : Diagram D×PrintedCantor→Diagram D,
        Measurable H ∧ ContinuousOn H {p | p.1∈printedGenericDiagrams D} ∧ Injective H ∧
        (∀ p,H p∈V∩printedGenericDiagrams D) ∧
        (∀ t≤a,∀ p q,Prefix D t (H p) (H q)↔Prefix D t p.1 q.1) ∧
        ∀ i p q,E i (H p) (H q)↔Prefix D (j i) p.1 q.1 := by
  let D := printedDiagramSpec S
  letI : PolishSpace (Diagram D) := diagramPolish D
  have hc : Countable (Rank a) := inferInstance
  choose j hBound hCut hLeast using fun i=>printedGenericCut_exists_least D (E i) (hExt i)
  obtain ⟨O,hNO,hO,G,hG,_,hSub,hImp⟩ := printedGenericCut_openPatch D E j hCut V hV hNV
  obtain ⟨singleTest,sOpen,sDense,sSub⟩ := denseOpenTestsBelowResidual hG
  let single : PrintedSingleOpenFamily S := ⟨⟨0,ha⟩,rfl,singleTest,sOpen,sDense⟩
  let OK (i : I) (k : Rank a) (P : PairWindowSpec) : Set (P.ExactPairChart S k) :=
    if k.1<j i then {d | ¬E i (P.exactChartDiagram S k false d) (P.exactChartDiagram S k true d)}
    else univ
  have hOK (i : I) (k : Rank a) (P : PairWindowSpec) : OK i k P∈residual _ := by
    by_cases hk : k.1<j i
    · simp only [OK,ite_eq_left hk]
      exact P.exactChart_disagreement_from_actual_amalgams hc S gap k (hMiddle k)
        (E i) (hE i) (hExt i) (hLeast i _ hk) (hB i)
    · simp [OK,hk]
  have hh (i : I) (k : Rank a) (P : PairWindowSpec) :=
    letI := P.exactPairChart_polish S k
    denseOpenTestsBelowResidual (hOK i k P)
  choose test tOpen tDense tSub using hh
  let tests : PrintedOrdinalPairTests S I := ⟨test,tOpen,tDense⟩
  obtain ⟨tag,alphabet,Q,B,R,hPool,hQ,hLookup,hTrace,hM,hC,hI,hRange,hPrefix⟩ :=
    hPrepare single tests gap O hO hNO
  let T := fun r ℓ w=>B (printedLookupKey tag r ℓ w)
  let C := printedConcreteMasterCorpus S hc tag alphabet Q T
  let H (p : Diagram D×PrintedCantor) := (R p).map (C p.1)
  have hIn (p : Diagram D×PrintedCantor) : H p∈G := sSub _ (hRange p).2
  refine ⟨j,fun i=>⟨hBound i,hCut i,hLeast i⟩,H,hM,hC,hI,
    fun p=>hSub ⟨(hRange p).1.1,hIn p⟩,fun t _=>hPrefix t,?_⟩
  intro i p q
  constructor
  · intro e
    by_contra hfail
    obtain ⟨k,hk,hPre,hSplit⟩ := printedLeastFailedComparisonRank D (j i) p.1 q.1 hfail
    obtain ⟨P,F,d,M,_hPrivate,_hCompat,hd,hm⟩ := hCorpus tests tag alphabet Q B hPool hQ hLookup hTrace
      i k p.1 q.1 hPre hSplit
    have hb := tSub i k P d hd
    simp only [OK,ite_eq_left hk,mem_ofPred_eq] at hb
    apply hb
    have hH₁ := hExt i ((R p).prefixRelated (C p.1) a)
    have hH₂ := hExt i ((R q).prefixRelated (C q.1) a)
    have hE_C : E i (C p.1) (C q.1) := (hE i).trans hH₁ ((hE i).trans e ((hE i).symm hH₂))
    have hL : E i (C p.1) (P.exactChartDiagram S k false d) := by
      rw [hm false]
      exact (hE i).trans (hExt i ((F false).prefixRelated (C p.1) a))
        (hExt i ((M false).prefixRelated ((F false).map (C p.1)) a))
    have hR : E i (C q.1) (P.exactChartDiagram S k true d) := by
      rw [hm true]
      exact (hE i).trans (hExt i ((F true).prefixRelated (C q.1) a))
        (hExt i ((M true).prefixRelated ((F true).map (C q.1)) a))
    exact (hE i).trans ((hE i).symm hL) ((hE i).trans hE_C hR)
  · intro e
    exact hImp i (H p) (hIn p) (H q) (hIn q) ((hPrefix (j i) p q).mpr e)

theorem printedOrdinaryCopy_from_realParameter {a : Ordinal.{u}} {D : DiagramSpec a}
    {I : Type v} (E : I→Diagram D→Diagram D→Prop) (j : I→Ordinal.{u})
    (V : Set (Diagram D)) (H : Diagram D×PrintedCantor→Diagram D)
    (hM : Measurable H) (hC : ContinuousOn H {p | p.1∈printedGenericDiagrams D})
    (hI : Injective H) (hR : ∀ p,H p∈V∩printedGenericDiagrams D)
    (hP : ∀ t≤a,∀ p q,Prefix D t (H p) (H q)↔Prefix D t p.1 q.1)
    (hK : ∀ i p q,E i (H p) (H q)↔Prefix D (j i) p.1 q.1) :
    ∃ h : Diagram D→Diagram D,
      Measurable h ∧ ContinuousOn h (printedGenericDiagrams D) ∧ Injective h ∧
      (∀ x,h x∈V∩printedGenericDiagrams D) ∧
      (∀ t≤a,∀ x y,Prefix D t (h x) (h y)↔Prefix D t x y) ∧
      ∀ i x y,E i (h x) (h y)↔Prefix D (j i) x y := by
  let z : PrintedCantor := fun _=>false
  let f : Diagram D→Diagram D×PrintedCantor := fun x=>(x,z)
  let h := H ∘ f
  have hf : Continuous f := continuous_id.prodMk continuous_const
  refine ⟨h,hM.comp (measurable_id.prodMk measurable_const),hC.comp hf.continuousOn (fun x hx=>hx),
    hI.comp (fun x y e=>congrArg Prod.fst e),fun x=>hR (f x),fun t ht x y=>hP t ht (f x) (f y),
    fun i x y=>hK i (f x) (f y)⟩

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedSimultaneousMain_from_exact_matchers
#print axioms InvariantsUniversality.Chapter4.Interval.printedOrdinaryCopy_from_realParameter

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
theorem printedCorpusPreparationForMain_ready {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) [Countable (Rank a)]
    {I : Type v} [Countable I] : PrintedCorpusPreparationForMain S hc (I:=I) := by
  intro single pair gap O hO hNO
  obtain ⟨tag,A,Q,B,R,hPool,_hSingle,hPair,hB,hT,hM,hC,hI,hRange,hPre⟩ :=
    printedActualCorpus_joint_parameterized_prefix_copy hc single pair.asFamily gap O hO hNO
  exact ⟨tag,A,Q,B,R,hPool,hPair,hB,hT,hM,hC,hI,hRange,hPre⟩
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedCorpusPreparationForMain_ready

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000


theorem printedWidthTwo_of_finiteTailSchedule {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (hTail : ∀ r : Rank a,∀ h : IsSuccLimit r.1,∀ n,
      ∃ q : Ordinal.{u},∃ d : ℕ,(L.stages r.1 h n).1=ω*q+((3*(d+1) : ℕ) : Ordinal.{u})) :
    PrintedWidthTwo (L:=L) a := by
  have every (r : Rank a) (o : Occurrence L r) : ∃ q : Ordinal.{u},ordinalBump q=r.1 := by
    obtain ⟨q,d,H⟩ := hTail o.limit o.isLimit o.index
    refine ⟨ω*q+(d : Ordinal.{u}),?_⟩
    have ht : (3 : Ordinal.{u})*(ω*q)=ω*q :=
      mul_omega0_dvd (by norm_num) (by exact_mod_cast natCast_lt_omega0 3) ⟨q,rfl⟩
    rw [←o.atRank,H,ordinalBump,add_assoc,mul_add,ht]
    push_cast
    rfl
  intro r s hr hs hlt
  obtain ⟨o⟩ := hr
  obtain ⟨p⟩ := hs
  obtain ⟨q,hq⟩ := every r o
  obtain ⟨k,hk⟩ := every s p
  exact hq ▸ hk ▸ ordinalBump_spacing (hq.symm ▸ hk.symm ▸ hlt)

/-- The exact two maps in Chapter 4, Theorem 4.1.1 (thm:transpair).
The same least cuts govern every pair of raw inputs and every choice of
real parameters; continuity is on the original dense G-delta carrier. -/
def PrintedTheorem411Conclusion {a : Ordinal.{u}} (D : DiagramSpec a) {I : Type v}
    (E : I→Diagram D→Diagram D→Prop) (V : Set (Diagram D)) : Prop :=
  ∃ j : I→Ordinal.{u},
    (∀ i,j i≤a ∧ PrintedGenericCut D (E i) (j i) ∧ ∀ t<j i,¬PrintedGenericCut D (E i) t) ∧
    (∃ h : Diagram D→Diagram D,
      Measurable h ∧ ContinuousOn h (printedGenericDiagrams D) ∧ Injective h ∧
      (∀ x,h x∈V∩printedGenericDiagrams D) ∧
      (∀ t≤a,∀ x y,Prefix D t (h x) (h y)↔Prefix D t x y) ∧
      ∀ i x y,E i (h x) (h y)↔Prefix D (j i) x y) ∧
    (∃ H : Diagram D×PrintedCantor→Diagram D,
      Measurable H ∧ ContinuousOn H {p | p.1∈printedGenericDiagrams D} ∧ Injective H ∧
      (∀ p,H p∈V∩printedGenericDiagrams D) ∧
      (∀ t≤a,∀ p q,Prefix D t (H p) (H q)↔Prefix D t p.1 q.1) ∧
      ∀ i p q,E i (H p) (H q)↔Prefix D (j i) p.1 q.1)

theorem printedTheorem411_of_widthTwo
    {L : LadderSystem.{u}} {a : Ordinal.{u}} [Countable (Rank a)]
    (S : PrintedSchedule L a) (ha : 0<a) (gap : PrintedWidthTwo (L:=L) a)
    {I : Type v} [Countable I]
    (E : I→Diagram (printedDiagramSpec S)→Diagram (printedDiagramSpec S)→Prop)
    (hE : ∀ i,Equivalence (E i))
    (hExt : ∀ i {x y},Prefix (printedDiagramSpec S) a x y→E i x y)
    (hB : ∀ i (Z : Type (u+1)) [TopologicalSpace Z] [PolishSpace Z]
      (g : Z→Diagram (printedDiagramSpec S)×Diagram (printedDiagramSpec S)),
      Continuous g→BaireMeasurableSet {z | E i (g z).1 (g z).2})
    (V : Set (Diagram (printedDiagramSpec S))) (hV : BaireMeasurableSet V)
    (hNV : Vᶜ∉residual _) :
    PrintedTheorem411Conclusion (printedDiagramSpec S) E V := by
  have hMiddle (k : Rank a) (U : CommonMiddleWindow) : U.ReindexesAllResidualTests S k :=
    CommonMiddleWindow.reindexesAllResidualTests_actualMaster gap
  have hC := printedPairedCorpusMatching_of_widthTwo S (inferInstance : Countable (Rank a)) (I:=I) gap
  have hPrep := printedCorpusPreparationForMain_ready S (inferInstance : Countable (Rank a)) (I:=I)
  obtain ⟨j,hj,H,hM,hCont,hInj,hR,hP,hK⟩ := printedSimultaneousMain_from_exact_matchers
    S ha gap E hE hExt (fun i Z _ _ l r hl hr=>hB i Z (fun z=>(l z,r z)) (hl.prodMk hr))
      V hV hNV hMiddle hC hPrep
  exact ⟨j,hj,printedOrdinaryCopy_from_realParameter E j V H hM hCont hInj hR hP hK,
    ⟨H,hM,hCont,hInj,hR,hP,hK⟩⟩

/-- Literal printed scope: the spacing guard follows from the
positive multiple-of-three finite tails of the chosen address levels. -/
theorem printed_theorem_4_1_1
    {L : LadderSystem.{u}} {a : Ordinal.{u}} [Countable (Rank a)]
    (S : PrintedSchedule L a) (ha : 0<a)
    (hTail : ∀ r : Rank a,∀ h : IsSuccLimit r.1,∀ n,
      ∃ q : Ordinal.{u},∃ d : ℕ,(L.stages r.1 h n).1=ω*q+((3*(d+1) : ℕ) : Ordinal.{u}))
    {I : Type v} [Countable I]
    (E : I→Diagram (printedDiagramSpec S)→Diagram (printedDiagramSpec S)→Prop)
    (hE : ∀ i,Equivalence (E i))
    (hExt : ∀ i {x y},Prefix (printedDiagramSpec S) a x y→E i x y)
    (hB : ∀ i (Z : Type (u+1)) [TopologicalSpace Z] [PolishSpace Z]
      (g : Z→Diagram (printedDiagramSpec S)×Diagram (printedDiagramSpec S)),
      Continuous g→BaireMeasurableSet {z | E i (g z).1 (g z).2})
    (V : Set (Diagram (printedDiagramSpec S))) (hV : BaireMeasurableSet V)
    (hNV : Vᶜ∉residual _) :
    PrintedTheorem411Conclusion (printedDiagramSpec S) E V :=
  printedTheorem411_of_widthTwo S ha (printedWidthTwo_of_finiteTailSchedule hTail) E hE hExt hB V hV hNV

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printed_theorem_4_1_1
