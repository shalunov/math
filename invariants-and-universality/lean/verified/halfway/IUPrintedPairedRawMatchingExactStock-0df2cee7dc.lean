
import IUPrintedGenericEarlyPairedScoringStock
import IUPrintedPairedMatchingTopologyStock

universe u v
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000

open PrintedActualChartFiniteState PrintedPairedChronologicalBlueprint
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {k : Rank a} {P : PairWindowSpec}

/-- The raw finite trial in one actual split-private reservoir. -/
def PrivateSplitFinitePrimitive (X : Bool→Diagram (printedDiagramSpec S)) : Prop :=
  ∀ (b : Bool),P.privatePart b=true → ∀ (w : (scheduleNode S k).physicalParent)
    (bw : List Bool) (pw : List ℕ)
    (lower : ∀ q : Rank a,q.1+1=k.1→List (ℕ×Bool))
    (upper : ∀ t : Rank a,k.1+1=t.1→List (ℕ×Bool)),
    (∀ q h,((lower q h).map Prod.fst).Nodup) →
    (∀ t h,((upper t h).map Prod.fst).Nodup) →
    ∀ N : Finset ℕ,∃ i∉N,(actualPairRankPosition S P k k b i).1=w ∧
      (∃ m,(P.splitDigitRaw S k b i).1=Sum.inr m) ∧
      (∀ h0 : k.1=0,occurrenceReadRaw P S k X (.base b k h0 i)∈printedFiniteWordCylinder bw) ∧
      (∀ (hl : IsSuccLimit k.1) (n : ℕ) (hn : n<pw.length),occurrenceReadRaw P S k X (.path b k hl i) n=pw[n]'hn) ∧
      (∀ q h,∀ p∈lower q h,occurrenceReadRaw P S k X (.bit b q k h i p.1)=p.2) ∧
      (∀ t h,∀ p∈upper t h,occurrenceReadRaw P S k X (.bit b k t h p.1 i)=p.2)

theorem PrivateSplitFinitePrimitive.stage {X : Bool→Diagram (printedDiagramSpec S)}
    (trial : PrivateSplitFinitePrimitive (S:=S) (P:=P) (k:=k) X)
    {B : TypedPairFinitePackets a} {V : Set (P.ExactPairChart S k)}
    (T : PrintedPairedChronologicalBlueprint S P k X B V)
    {n : ℕ} (s : T.Stage n) (b : Bool) (J m : ℕ)
    (hm : (P.splitDigitRaw S k b J).1=Sum.inr m) : T.PrivateSplitTrial s b J := by
  let z := (P.exactChartDiagram S k · T.center)
  let w := s.packet.prospectiveParent P S k k b J
  let hF : ∀ b r i,(IdPair (S:=S) b).perm r i=i := fun _ _ _=>rfl
  have hb : P.privatePart b=true := by
    have H := (P.splitDigitRaw S k b J).2
    rw [hm] at H
    exact H
  let lower (q : Rank a) (h : q.1+1=k.1) := s.lowerPorts z b q k h J
  let upper (t : Rank a) (h : k.1+1=t.1) := s.upperPorts z b k t h J
  let depth := ((T.W b).map PrintedRawFiniteRead.readSpan).foldr max 0
  have hBound (q : PrintedRawFiniteRead L S) (hq : q∈T.W b) : q.readSpan≤depth :=
    List.map_entry_le_foldMax _ _ _ hq
  let bw := if h0 : k.1=0 then completeTableauWord depth (occurrenceReadRaw P S k z (.base b k h0 J)) else []
  let pw := if hh : IsSuccLimit k.1 then completeTableauWord depth (s.actualSingleReferencePath T.center b k J hh) else []
  intro N
  obtain ⟨i,hi,hPar,hPr,hBase,hPath,hLow,hHigh⟩ := trial b hb w bw pw lower upper (fun q h=>s.lowerPorts_nodup z b q k h J)
      (fun t h=>s.upperPorts_nodup z b k t h J) N
  refine ⟨i,hi,hPar,hPr,⟨?_,?_,hLow,hHigh⟩⟩
  · intro h0 src j v hW
    have hb : occurrenceReadRaw P S k X (.base b k h0 i)∈
        printedFiniteWordCylinder (completeTableauWord depth (occurrenceReadRaw P S k z (.base b k h0 J))) := by
      simpa only [bw,dite_eq_left h0] using hBase h0
    have hj : j<depth := hBound (.base k h0 src J j v) hW
    exact (completeTableauWord_reads depth _ _ hb j hj).trans (T.centerReads b _ hW)
  · intro hh src m u j hW hj
    have hd : m+1≤depth := hBound (.path k hh src J m u j) hW
    have hp (q : Fin (m+1)) :
        occurrenceReadRaw P S k X (.path b k hh i) q.1=s.actualSingleReferencePath T.center b k J hh q.1 := by
      have ht' : q.1<pw.length := by simpa [pw,hh,completeTableauWord] using q.2.trans_le hd
      have hGet : pw[q.1]'ht'=s.actualSingleReferencePath T.center b k J hh q.1 := by
        have GR (e : pw=completeTableauWord depth (s.actualSingleReferencePath T.center b k J hh)) :
            pw[q.1]'ht'=s.actualSingleReferencePath T.center b k J hh q.1 := by
          revert ht'
          rw [e]
          exact fun h=>List.getElem_ofFn h
        exact GR (by simp [pw,hh])
      exact (hPath hh q.1 ht').trans hGet
    exact (congrArg (S.words k m) (funext hp)).trans
      (s.actualSingleReferencePath_matches hF T.center b k J hh m j hj (T.centerReads b _ hW))

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrivateSplitFinitePrimitive.stage

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

open PrintedActualChartFiniteState PrintedPairedChronologicalBlueprint
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {k : Rank a} {P : PairWindowSpec}

/-- A real partial roster transport, certified by a legal whole matching;
this excludes a fake pick that would treat an inherited class bit as free. -/
def PrintedSourceRolePick (b : Bool) (A : Finset (PrintedRawPairSource (a:=a)))
    (pick : Rank a→ℕ→ℕ) : Prop :=
  ∃ M : P.PhysicalPairMotion S k, ∀ (r : Rank a) (j : ℕ),
    (⟨b,r,j⟩ : PrintedRawPairSource (a:=a))∈A → (M.side b).perm r (pick r j)=j

/-- The four finite class/member donor rules stated directly on an
arbitrary enumerated source. No target chart, packet or ordering is
a parameter. A finite roster of raw probes is described by its own
labels and a raw index at each label; owner equalities alone bind bits. -/
structure PrintedRawPairClassExtension (X : Bool→Diagram (printedDiagramSpec S)) : Prop where
  firstNew : ∀ (r : Rank a) (hr : r.1=k.1+1) (b : Bool) (w : (scheduleNode S r).physicalParent)
      (K : ActiveClassKind P.occurs b) (A : Finset (PrintedRawPairSource (a:=a)))
      (pick : Rank a→ℕ→ℕ), PrintedSourceRolePick (S:=S) (P:=P) (k:=k) b A pick →
      ∀ occupied : Finset ℕ, PrintedRoleTrialBase (S:=S) (P:=P) (k:=k) (fun i : ℕ=>i∉occupied)
      (fun i=>printedFirstClassPort S P k r hr.symm b A pick
        (printedRawFirstClassSlot S P k r hr b w K i)) X
  extraNew : ∀ (q r : Rank a) (hq : q.1=k.1+1) (hr : r.1=k.1+2) (h : q.1+1=r.1)
      (b : Bool) (hb : P.extra b=true) (w : (scheduleNode S r).physicalParent)
      (A : Finset (PrintedRawPairSource (a:=a))) (pick : Rank a→ℕ→ℕ), PrintedSourceRolePick (S:=S) (P:=P) (k:=k) b A pick →
      ∀ occupied : Finset ℕ, PrintedRoleTrialBase (S:=S) (P:=P) (k:=k) (fun i : ℕ=>i∉occupied)
      (fun i=>printedExtraClassFiniteLowerPort S P k q r hq h b A pick
        (printedRawExtraClassSlot S P k r hr b hb w i)) X
  firstMember : ∀ (r : Rank a) (hr : r.1=k.1+1) (b : Bool) (hb : (!(P.privatePart b))=false)
      (w : (scheduleNode S r).physicalParent) (K : ActiveClassKind P.occurs b) (cl : ℕ)
      (A : Finset (PrintedRawPairSource (a:=a))) (pick : Rank a→ℕ→ℕ), PrintedSourceRolePick (S:=S) (P:=P) (k:=k) b A pick →
      ∀ occupied : Finset ℕ, PrintedRoleTrialBase (S:=S) (P:=P) (k:=k) (fun i : ℕ=>i∉occupied)
      (fun i=>printedMemberFreePort k r hr.symm b (fun j=>¬P.splitCommonRaw S k b j)
        A pick (printedRawFirstMemberSlot S P k r hr b w K hb cl i)) X
  extraMember : ∀ (q r : Rank a) (hq : q.1=k.1+1) (hr : r.1=k.1+2) (h : q.1+1=r.1)
      (b : Bool) (hb : P.extra b=true) (w : (scheduleNode S r).physicalParent) (cl : ℕ)
      (A : Finset (PrintedRawPairSource (a:=a))) (pick : Rank a→ℕ→ℕ), PrintedSourceRolePick (S:=S) (P:=P) (k:=k) b A pick →
      ∀ occupied : Finset ℕ, PrintedRoleTrialBase (S:=S) (P:=P) (k:=k) (fun i : ℕ=>i∉occupied)
      (fun i=>printedMemberFreePort q r h b (fun j=>(P.classDigitRaw S k q hq b j).1.1≠.twoSided)
        A pick (printedRawExtraMemberSlot S P k r hr b hb w cl i)) X

/-- Literal source-only finite extension on a constrained pair. -/
structure PrintedPairedRawLocalExtensions (X : Bool→Diagram (printedDiagramSpec S)) : Prop where
  prefixOrdinary : PrintedPairPrefixExtension (S:=S) (P:=P) (k:=k) X
  sharedSplit : SharedSplitFinitePrimitive (S:=S) (P:=P) (k:=k) X
  privateSplit : PrivateSplitFinitePrimitive (S:=S) (P:=P) (k:=k) X
  sideSuccessor : PrintedSideOrdinarySuccessorExtension S P k X (IdPair (S:=S))
  sideLimit : PrintedSideOrdinaryLimitExtension S P k X
  classes : PrintedRawPairClassExtension (S:=S) (P:=P) (k:=k) X

/-- The source hypotheses supply all finite deployment roles, including
virtual class cells and real forced singletons, without a chart oracle. -/
theorem PrintedPairedRawLocalExtensions.literalTrials
    {X : Bool→Diagram (printedDiagramSpec S)}
    (H : PrintedPairedRawLocalExtensions (S:=S) (P:=P) (k:=k) X)
    (gap : PrintedWidthTwo (L:=L) a) (hX : P.PhysicalPairCompatible S k X)
    {B : TypedPairFinitePackets a} {V : Set (P.ExactPairChart S k)}
    (T : PrintedPairedChronologicalBlueprint S P k X B V) : T.LiteralTrials := by
  have hPick {n : ℕ} (C : T.Stage n) (b : Bool) :
      PrintedSourceRolePick (S:=S) (P:=P) (k:=k) b (T.active n) (C.pick b) :=
    ⟨C.packet.installedMotion P S gap k,fun r j hj=>C.picked_perm_eq (fun _ _ _=>rfl) b r j hj⟩
  refine ⟨⟨?_,?_,?_,H.sideSuccessor,H.sideLimit⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro n C r hr J _ _
    exact H.prefixOrdinary.stage hX T C r hr J
  · intro n C J _ hJ eJ _
    exact T.sharedSplit_provides_scores gap hX H.sharedSplit C J hJ eJ
  · intro n C b j m hm _ _
    exact H.privateSplit.stage T C b j m hm
  · intro n C r hr key _ b J _ _ _
    let K := (P.classDigitRaw S k r hr b J).1
    let w := T.sourceParent C b r J
    exact H.classes.firstNew r hr b w K (T.active n.1) (C.pick b) (hPick C b)
      (C.packet.firstClasses ((scheduleNode S r).physicalParentCode w) K.1).domain
  · intro n C q r hq hr h b hb key _ J _ _
    let w := T.sourceParent C b r J
    exact H.classes.extraNew q r hq hr h b hb w (T.active n.1) (C.pick b) (hPick C b)
      (C.packet.extraClasses b ((scheduleNode S r).physicalParentCode w)).domain
  · intro n C r hr b hb J A
    let w := T.sourceParent C b r J
    exact H.classes.firstMember r hr.symm b hb w A.K A.iC (T.active n) (C.pick b) (hPick C b)
      (C.packet.firstMembers b ((scheduleNode S r).physicalParentCode w) A.K.1 A.iC).domain
  · intro n C q r hq hr h b hb J A
    let w := T.sourceParent C b r J
    exact H.classes.extraMember q r hq hr h b hb w A.iC (T.active n) (C.pick b) (hPick C b)
      (C.packet.extraMembers b ((scheduleNode S r).physicalParentCode w) A.iC).domain

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPairedRawLocalExtensions.literalTrials

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology MeasureTheory
open scoped Classical Topology
noncomputable section

local instance : TopologicalSpace (Equiv.Perm ℕ) :=
  InvariantsUniversality.PolishPermutation.permTopology

variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {k : Rank a} {P : PairWindowSpec}

/-- The printed hypotheses before stage construction: tied data,
semantic finite extension, distinct whole-tree slots, and the
countable test's finite fixed-payload sections. -/
structure PrintedPairedRawMatchingHypotheses (X : Bool→Diagram (printedDiagramSpec S))
    (U : ℕ→Set (P.ExactPairChart S k)) : Prop where
  compatible : P.PhysicalPairCompatible S k X
  distinct : P.PointOwnersDistinct S k X
  extension : PrintedPairedRawLocalExtensions (S:=S) (P:=P) (k:=k) X
  payloadSections : ∀ n (B : PrintedFiniteTypedPacket (a:=a)) (A : Finset (PrintedRawPairSource (a:=a))),
    Dense ((fun q=>(P.selectedPayloadSplit S k A).symm
      (((P.selectedPayloadSplit S k A) (PrintedActualOldPathSeed.temporaryChart (B:=B.1) (z:=X))).1,q)) ⁻¹' U n)

theorem PrintedPairedRawMatchingHypotheses.to_selected_trials
    {X : Bool→Diagram (printedDiagramSpec S)} {U : ℕ→Set (P.ExactPairChart S k)}
    (H : PrintedPairedRawMatchingHypotheses (S:=S) (P:=P) (k:=k) X U)
    (gap : PrintedWidthTwo (L:=L) a) :
    PrintedPairedMatchingHypotheses (S:=S) (P:=P) (k:=k) X U :=
  ⟨H.compatible,H.distinct,H.payloadSections,fun _ _ T=>H.extension.literalTrials gap H.compatible T⟩

/-- Actual dense G-delta in the full legal pointwise matching space,
starting only from the printed source-local extension rules. -/
theorem PrintedPairedRawMatchingHypotheses.denseGdelta
    {X : Bool→Diagram (printedDiagramSpec S)} {U : ℕ→Set (P.ExactPairChart S k)}
    (H : PrintedPairedRawMatchingHypotheses (S:=S) (P:=P) (k:=k) X U)
    (hc : Countable (Rank a)) (gap : PrintedWidthTwo (L:=L) a) (hOpen : ∀ n,IsOpen (U n))
    (V : Set (P.ExactPairChart S k)) (hV : (⋂ n,U n)⊆V) :
    ∃ G : Set (P.PolishMatchingCarrier S k),Dense G ∧ IsGδ G ∧
      ∀ f∈G,∃ d : P.ExactPairChart S k,
        (∀ b,P.exactChartDiagram S k b d=(f.toMotion.side b).map (X b)) ∧ d∈V :=
  (H.to_selected_trials gap).denseGdelta hc gap hOpen V hV

/-- Borel choice on arbitrary Borel families of actual enumerated raw
pairs with the printed hypotheses, not only a constructed corpus. -/
theorem printedPairedRawMatching_borel {Y : Type v} [MeasurableSpace Y]
    (hc : Countable (Rank a)) (gap : PrintedWidthTwo (L:=L) a)
    (x : Y→Bool→Diagram (printedDiagramSpec S)) (hx : Measurable x)
    (U : ℕ→Set (P.ExactPairChart S k)) (oU : ∀ n,IsOpen (U n))
    (H : ∀ y,PrintedPairedRawMatchingHypotheses (S:=S) (P:=P) (k:=k) (x y) U)
    (B₀ : PrintedFiniteTypedPacket (a:=a)) (V : Set (P.ExactPairChart S k)) (hV : (⋂ n,U n)⊆V) :
    ∃ (M : Y→P.PhysicalPairMotion S k) (d : Y→P.ExactPairChart S k),
      @Measurable Y (P.PolishMatchingCarrier S k) _ (borel _) (fun y=>(M y).toPolish) ∧
      @Measurable Y (P.ExactPairChart S k) _ (borel _) d ∧
      (∀ y b r i j,B₀.1.stableVertex P S k r b i j→((M y).side b).perm r i=j) ∧
      (∀ y b,P.exactChartDiagram S k b (d y)=((M y).side b).map (x y b)) ∧
      ∀ y,d y∈V :=
  printedPairedMatching_borel hc gap x hx U oU (fun y=>(H y).to_selected_trials gap) B₀ V hV

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPairedRawMatchingHypotheses.denseGdelta
#print axioms InvariantsUniversality.Chapter4.Interval.printedPairedRawMatching_borel
