import IUPrintedChronologicalVertexDispatchFused
import IUPrintedActualIndependentAllRankTrialsStock
import IUPrintedMasterChartReadbackStock
import IUPrintedMasterSplitPortNormalizationStock

universe u v w z

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
namespace CommonMiddleWindow
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {U : CommonMiddleWindow}
    {S : PrintedSchedule L a} {k : Rank a}

def commonAdjacentReservoir (U : CommonMiddleWindow) : ∀ l b : Bool, ActualSplitTrialReservoir U l b
  | false,false=>.commonEndpoint false
  | false,true=>.commonMiddle false
  | true,false=>.commonMiddle true
  | true,true=>.commonEndpoint true

@[simp] theorem commonAdjacentReservoir_role (U : CommonMiddleWindow) (l b : Bool) :
    (U.commonAdjacentReservoir l b).role=.common l := by cases l <;> cases b <;> rfl

theorem commonAdjacentReservoir_upperPort (l b : Bool) (r : Rank a) (h : r.1=k.1+1) (i : ℕ) :
    (U.commonAdjacentReservoir l b).upperPort S k r h i=
      .common l ((U.endpointPair l).firstClassKey S k r h b i) := by cases l <;> cases b <;> rfl

theorem commonAdjacentReservoir_position (l b : Bool) (p : (scheduleNode S k).physicalParent) (n : ℕ) :
    (actualPairRankPosition S (U.endpointPair l) k k b ((U.commonAdjacentReservoir l b).raw U S k p n)).1=p ∧
    ((U.endpointPair l).splitDigitRaw S k b ((U.commonAdjacentReservoir l b).raw U S k p n)).1=.inl n := by
  cases l <;> cases b
  · have h := U.rawEndpointSplit_position S k false p n
    exact ⟨(scheduleNode S k).physicalParentCode.injective h.1,h.2⟩
  · have h := U.rawMiddleSplit_position S k false p n
    exact ⟨(scheduleNode S k).physicalParentCode.injective h.1,h.2⟩
  · have h := U.rawMiddleSplit_position S k true p n
    exact ⟨(scheduleNode S k).physicalParentCode.injective h.1,h.2⟩
  · have h := U.rawEndpointSplit_position S k true p n
    exact ⟨(scheduleNode S k).physicalParentCode.injective h.1,h.2⟩

theorem commonAdjacentReservoir_raw_inj (l b : Bool) (p : (scheduleNode S k).physicalParent) :
    Injective (fun n=>(U.commonAdjacentReservoir l b).raw U S k p n) := by
  intro n m e
  have E := congrArg (fun i=>((U.endpointPair l).splitDigitRaw S k b i).1) e
  rw [(commonAdjacentReservoir_position l b p n).2,(commonAdjacentReservoir_position l b p m).2] at E
  exact Sum.inl.inj E

theorem commonAdjacentReservoir_incoming_same (gap : PrintedWidthTwo (L:=L) a)
    (l b c : Bool) (p : (scheduleNode S k).physicalParent) (q : Rank a) (h : q.1+1=k.1) (i n : ℕ) :
    (U.commonAdjacentReservoir l b).incomingSite p n q h i =
      (U.commonAdjacentReservoir l c).incomingSite p n q h i := by
  apply congrArg (ActualMasterSite.bit q k h)
  apply U.incomingSplitName_injective gap q h
  change PrintedExtendedJunctionBit.incoming (U.splitPhysicalName S k
    (l,b,(U.commonAdjacentReservoir l b).raw U S k p n)) i =
      PrintedExtendedJunctionBit.incoming (U.splitPhysicalName S k
    (l,c,(U.commonAdjacentReservoir l c).raw U S k p n)) i
  rw [(U.commonAdjacentReservoir l b).raw_identity p n,(U.commonAdjacentReservoir l c).raw_identity p n,
    U.commonAdjacentReservoir_role,U.commonAdjacentReservoir_role]

theorem commonAdjacentReservoir_vertex_same (l b c : Bool)
    (p : (scheduleNode S k).physicalParent) (n : ℕ) :
    Quot.mk (U.vertexSiteStep S k k) (l,b,(U.commonAdjacentReservoir l b).raw U S k p n) =
      Quot.mk _ (l,c,(U.commonAdjacentReservoir l c).raw U S k p n) := by
  apply U.vertexQuotient_shared S k k l
  exact (commonSplitLowerOwner l b p n _ (U.commonAdjacentReservoir_role l b)).1.trans
    (commonSplitLowerOwner l c p n _ (U.commonAdjacentReservoir_role l c)).1.symm

abbrev SplitLowerProbe (k : Rank a) := OrdinaryIncoming k×ℕ×Bool
abbrev SplitUpperProbe (k : Rank a) := OrdinaryOutgoing k×Bool×ℕ×Bool

def commonAdjacentReq (U : CommonMiddleWindow) (l b : Bool) (d : RawSplitDemand k) :
    ActualTypedSplitRequest U k (.common l) :=
  ⟨l,b,U.commonAdjacentReservoir l b,U.commonAdjacentReservoir_role l b,d⟩

def commonAdjacentDataReq (U : CommonMiddleWindow) (l : Bool)
    (F : Finset (SplitLowerProbe k)) (G : Finset (SplitUpperProbe k))
    (B : Option (PLift (k.1=0)×List Bool)) (P : Option (OrdinaryPathWord k)) :
    ((F⊕G)⊕(B.toFinset⊕P.toFinset))→ActualTypedSplitRequest U k (.common l)
  | .inl (.inl i) => U.commonAdjacentReq l false (.incoming i.1.1.1 i.1.1.2 i.1.2.1 i.1.2.2)
  | .inl (.inr j) => U.commonAdjacentReq l j.1.2.1 (.outgoing j.1.1.1 j.1.1.2.symm j.1.2.2.1 j.1.2.2.2)
  | .inr (.inl w) => U.commonAdjacentReq l false (.payload w.1.1.down w.1.2)
  | .inr (.inr w) => U.commonAdjacentReq l false (.path w.1.1.down w.1.2)

def CommonAdjacentPattern (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k : Rank a) (l : Bool)
    (F : Finset (SplitLowerProbe k)) (G : Finset (SplitUpperProbe k)) (B : Option (PLift (k.1=0)×List Bool))
    (P : Option (OrdinaryPathWord k)) : Prop :=
    Function.Injective (fun w=>(U.commonAdjacentDataReq l F G B P w).port S)

/-- Every normalized finite common split profile has one actual
jointly chosen index in both legs. The two readings for lower bits
and nonbit fields are the exact common physical slot; upper first
classes need only match their physical class key. -/
theorem commonAdjacent_split_realizes (gap : PrintedWidthTwo (L:=L) a) (A : ActualMasterBank U S k)
    (l : Bool) (p : (scheduleNode S k).physicalParent) (N : Finset ℕ)
    (F : Finset (SplitLowerProbe k)) (G : Finset (SplitUpperProbe k))
    (B : Option (PLift (k.1=0)×List Bool)) (P : Option (OrdinaryPathWord k))
    (hF : U.CommonAdjacentPattern S k l F G B P)
    (all : ∀ (v : PrintedSplitRole) (p : (scheduleNode S k).physicalParent)
      (G : Finset (ActualTypedSplitRequest U k v)),
      Injective (fun t : G=>t.1.port S)→
      ∀ N,∃ n≥N,∀ t : G,A (t.1.site p n)∈t.1.openTest p n) :
    ∃ n, let i : Bool→ℕ := fun b=>(U.commonAdjacentReservoir l b).raw U S k p n
      i false∉N ∧
      (∀ b,(actualPairRankPosition S (U.endpointPair l) k k b (i b)).1=p ∧
        ((U.endpointPair l).splitDigitRaw S k b (i b)).1=.inl n) ∧
      (∀ b (j : F),occurrenceReadRaw (U.endpointPair l) S k (A.adjacentDiagram l)
        (.bit b j.1.1.1 k j.1.1.2 (i b) j.1.2.1)=j.1.2.2) ∧
      (∀ b (j : G) (t : ℕ),
        (U.endpointPair l).firstClassKey S k j.1.1.1 j.1.1.2.symm b t =
          (U.endpointPair l).firstClassKey S k j.1.1.1 j.1.1.2.symm j.1.2.1 j.1.2.2.1 →
        occurrenceReadRaw (U.endpointPair l) S k (A.adjacentDiagram l)
          (.bit b k j.1.1.1 j.1.1.2 t (i b))=j.1.2.2.2) ∧
      (∀ b (w : B.toFinset), occurrenceReadRaw (U.endpointPair l) S k (A.adjacentDiagram l)
        (.base b k w.1.1.down (i b))∈printedFiniteWordCylinder w.1.2) ∧
      (∀ b (w : P.toFinset), occurrenceReadRaw (U.endpointPair l) S k (A.adjacentDiagram l)
        (.path b k w.1.1.down (i b))∈printedFiniteWordCylinder w.1.2) := by
  let f := U.commonAdjacentDataReq l F G B P
  let C := Finset.univ.image f
  have hC : Injective (fun x : C=>x.1.port S) := by
    intro x y e
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp x.2
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp y.2
    have ii : i=j := hF ((congrArg (ActualTypedSplitRequest.port S) hi).trans
      (e.trans (congrArg (ActualTypedSplitRequest.port S) hj).symm))
    exact Subtype.ext (hi.symm.trans (ii ▸ hj))
  let ix := fun n=>(U.commonAdjacentReservoir l false).raw U S k p n
  have hIx : Injective ix := commonAdjacentReservoir_raw_inj l false p
  obtain ⟨N',hN'⟩ := Finset.exists_nat_subset_range (N.preimage ix hIx.injOn)
  obtain ⟨n,hn,h⟩ := all (.common l) p C hC N'
  have h' (x : (↥F⊕↥G)⊕(↥B.toFinset⊕↥P.toFinset)) : A ((f x).site p n)∈(f x).openTest p n :=
    h ⟨f x,Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩⟩
  refine ⟨n,(fun hm=>(not_lt_of_ge hn) (Finset.mem_range.mp (hN' (Finset.mem_preimage.mpr hm)))),
    (fun b=>commonAdjacentReservoir_position l b p n),?_,?_,?_,?_⟩
  · intro b j
    rw [A.adjacent_rawBit]
    change A ((U.commonAdjacentReservoir l b).incomingSite p n j.1.1.1 j.1.1.2 j.1.2.1)=_
    have E := commonAdjacentReservoir_incoming_same (S:=S) (U:=U) gap l b false p j.1.1.1 j.1.1.2 j.1.2.1 n
    have ee : Quot.mk (U.bitSiteStep S k j.1.1.1 k j.1.1.2)
            (l,b,(U.commonAdjacentReservoir l b).raw U S k p n,j.1.2.1) =
        Quot.mk _ (l,false,(U.commonAdjacentReservoir l false).raw U S k p n,j.1.2.1) := by
      injection E
    exact (congrArg (fun t=>A (.bit j.1.1.1 k j.1.1.2 t)) ee).trans (h' (.inl (.inl j)))
  · intro b j t ht
    rw [A.adjacent_rawBit]
    change A ((U.commonAdjacentReservoir l b).outgoingSite p n j.1.1.1 j.1.1.2.symm t)=_
    have E := commonSplitOutgoingOwner_same j.1.1.1 j.1.1.2.symm l b j.1.2.1 p n t j.1.2.2.1
      _ _ (U.commonAdjacentReservoir_role l b) (U.commonAdjacentReservoir_role l j.1.2.1) ht
    have ee : Quot.mk (U.bitSiteStep S k k j.1.1.1 j.1.1.2)
          (l,b,t,(U.commonAdjacentReservoir l b).raw U S k p n)=
        Quot.mk _ (l,j.1.2.1,j.1.2.2.1,(U.commonAdjacentReservoir l j.1.2.1).raw U S k p n) := by
      injection E
    exact (congrArg (fun t=>A (.bit k j.1.1.1 j.1.1.2 t)) ee).trans (h' (.inl (.inr j)))
  · intro b w
    rw [A.adjacent_rawPayload]
    change A.readFields.payload k w.1.1.down
      (Quot.mk _ (l,b,(U.commonAdjacentReservoir l b).raw U S k p n))∈printedFiniteWordCylinder w.1.2
    rw [commonAdjacentReservoir_vertex_same l b false p n]
    exact h' (.inr (.inl w))
  · intro b w
    rw [A.adjacent_rawPath]
    have he : U.actualSitePathWarp S k k w.1.1.down (l,b,(U.commonAdjacentReservoir l b).raw U S k p n)
        (A (.path k w.1.1.down (Quot.mk _ (l,b,(U.commonAdjacentReservoir l b).raw U S k p n)))) =
      A ((U.commonAdjacentReservoir l b).pathSite p n w.1.1.down) := by
      rw [←(U.commonAdjacentReservoir l b).actualMaster_path_reads A p n w.1.1.down]
      cases l <;> cases b <;> rfl
    rw [he]
    have E := h' (.inr (.inr w))
    change A ((U.commonAdjacentReservoir l false).pathSite p n w.1.1.down)∈printedFiniteWordCylinder w.1.2 at E
    change A (.path k w.1.1.down (Quot.mk _ (l,b,(U.commonAdjacentReservoir l b).raw U S k p n)))∈_
    exact (congrArg (fun x : U.VertexQuotient S k k=>A (.path k w.1.1.down x))
      (commonAdjacentReservoir_vertex_same l b false p n)).symm ▸ E

end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.commonAdjacent_split_realizes


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
namespace PrintedActualChartFiniteState
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a} {k : Rank a}
    {P : PairWindowSpec} {x : Bool→Diagram (printedDiagramSpec S)}
    {F : Bool→RawReindexing (printedDiagramSpec S)}
    {W : Bool→List (PrintedRawFiniteRead L S)} {A : Finset (PrintedRawPairSource (a:=a))}

theorem picked_perm_eq (B : PrintedActualChartFiniteState P S k x F W A)
    (hF : ∀ b r i,(F b).perm r i=i)
    (b : Bool) (r : Rank a) (j : ℕ) (h : (⟨b,r,j⟩ : PrintedRawPairSource)∈A) :
    (B.packet.installedReindex P S k b).perm r (B.pick b r j)=j := by
  have E := B.placed b r j h B.packet (fun _ => Finset.Subset.refl _)
  rwa [hF] at E

theorem equal_picked_prefix_indices (B : PrintedActualChartFiniteState P S k x F W A)
    (hF : ∀ b r i,(F b).perm r i=i)
    (b c : Bool) (r : Rank a) (hr : r.1<k.1) (i j : ℕ)
    (hi : (⟨b,r,i⟩ : PrintedRawPairSource)∈A) (hj : (⟨c,r,j⟩ : PrintedRawPairSource)∈A)
    (he : B.pick b r i=B.pick c r j) : i=j := by
  have h₁ := B.picked_perm_eq hF b r i hi
  have h₂ := B.picked_perm_eq hF c r j hj
  have e : (B.packet.installedReindex P S k b).perm r=(B.packet.installedReindex P S k c).perm r := by
    cases b <;> cases c
    · rfl
    · exact B.packet.installedReindex_prefix P S k r hr
    · exact (B.packet.installedReindex_prefix P S k r hr).symm
    · rfl
  rw [e,he,h₂] at h₁
  exact h₁.symm

theorem equal_picked_firstClassKeys (B : PrintedActualChartFiniteState P S k x F W A)
    (gap : PrintedWidthTwo (L:=L) a) (hF : ∀ b r i,(F b).perm r i=i)
    (b c : Bool) (r : Rank a) (hr : r.1=k.1+1) (i j : ℕ)
    (hi : (⟨b,r,i⟩ : PrintedRawPairSource)∈A) (hj : (⟨c,r,j⟩ : PrintedRawPairSource)∈A)
    (he : P.firstClassKey S k r hr b (B.pick b r i)=P.firstClassKey S k r hr c (B.pick c r j)) :
    P.firstClassKey S k r hr b i=P.firstClassKey S k r hr c j := by
  have E := (B.packet.firstKey_iff P S gap k r hr b c (B.pick b r i) (B.pick c r j)).mpr he
  rwa [B.picked_perm_eq hF b r i hi,B.picked_perm_eq hF c r j hj] at E

end PrintedActualChartFiniteState

namespace PairWindowSpec
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a} {k : Rank a}

theorem commonSplit_chart_raw_lower_agree (P : PairWindowSpec) (d : P.ExactPairChart S k)
    (J : Bool→ℕ) (eJ : ∀ b c,P.vertexOwner S k k b (J b)=P.vertexOwner S k k c (J c))
    (q : Rank a) (hq : q.1+1=k.1) (b c : Bool) (i : ℕ) :
    occurrenceReadRaw P S k (P.exactChartDiagram S k · d) (.bit b q k hq (J b) i) =
    occurrenceReadRaw P S k (P.exactChartDiagram S k · d) (.bit c q k hq (J c) i) := by
  have hl : q.1<k.1 := (lt_add_one _).trans_eq hq
  have HB : P.bitOwner S k q k (printedPairEdgeMode k q k hq) b (J b) i=
      P.bitOwner S k q k (printedPairEdgeMode k q k hq) c (J c) i := by
    simp only [printedPairEdgeMode_beforeSplit (le_rfl : k.1≤k.1),bitOwner]
    have H (b : Bool) : P.vertexOwner S k q b i=.prefix i := by simp [vertexOwner,hl]
    rw [H b,H c,eJ b c]
  have e : P.occurrenceOwner S k (.bit b q k hq (J b) i)=P.occurrenceOwner S k (.bit c q k hq (J c) i) :=
    congrArg (PrintedPairOwner.bit k) HB
  exact P.rawPairCompatible_of_chart S k d _ _ e

theorem commonSplit_chart_raw_upper_agree (P : PairWindowSpec) (d : P.ExactPairChart S k)
    (J : Bool→ℕ) (eJ : ∀ b c,P.vertexOwner S k k b (J b)=P.vertexOwner S k k c (J c))
    (hJ : ∀ b,P.splitCommonRaw S k b (J b))
    (r : Rank a) (hr : r.1=k.1+1) (b c : Bool) (i j : ℕ)
    (e : P.firstClassKey S k r hr b i=P.firstClassKey S k r hr c j) :
    occurrenceReadRaw P S k (P.exactChartDiagram S k · d) (.bit b k r hr.symm i (J b)) =
    occurrenceReadRaw P S k (P.exactChartDiagram S k · d) (.bit c k r hr.symm j (J c)) := by
  have HB : P.bitOwner S k k r (printedPairEdgeMode k k r hr.symm) b i (J b)=
      P.bitOwner S k k r (printedPairEdgeMode k k r hr.symm) c j (J c) := by
    simp [printedPairEdgeMode,hr,bitOwner,hJ,eJ b c,e]
  have e' : P.occurrenceOwner S k (.bit b k r hr.symm i (J b))=
    P.occurrenceOwner S k (.bit c k r hr.symm j (J c)) :=
    congrArg (PrintedPairOwner.bit r) HB
  exact P.rawPairCompatible_of_chart S k d _ _ e'

theorem commonSplit_chart_raw_base_agree (P : PairWindowSpec) (d : P.ExactPairChart S k)
    (J : Bool→ℕ) (eJ : ∀ b c,P.vertexOwner S k k b (J b)=P.vertexOwner S k k c (J c))
    (h : k.1=0) (b c : Bool) :
    occurrenceReadRaw P S k (P.exactChartDiagram S k · d) (.base b k h (J b)) =
    occurrenceReadRaw P S k (P.exactChartDiagram S k · d) (.base c k h (J c)) := by
  have e : P.occurrenceOwner S k (.base b k h (J b))=P.occurrenceOwner S k (.base c k h (J c)) :=
    congrArg (PrintedPairOwner.base k) (eJ b c)
  exact P.rawPairCompatible_of_chart S k d _ _ e

theorem commonSplit_chart_raw_path_agree (P : PairWindowSpec) (d : P.ExactPairChart S k)
    (J : Bool→ℕ) (eJ : ∀ b c,P.vertexOwner S k k b (J b)=P.vertexOwner S k k c (J c))
    (h : IsSuccLimit k.1) (b c : Bool) :
    occurrenceReadRaw P S k (P.exactChartDiagram S k · d) (.path b k h (J b)) =
    occurrenceReadRaw P S k (P.exactChartDiagram S k · d) (.path c k h (J c)) := by
  have e : P.occurrenceOwner S k (.path b k h (J b))=P.occurrenceOwner S k (.path c k h (J c)) :=
    congrArg (PrintedPairOwner.path k) (eJ b c)
  exact P.rawPairCompatible_of_chart S k d _ _ e

end PairWindowSpec
end
end InvariantsUniversality.Chapter4.Interval
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
namespace CommonMiddleWindow
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {U : CommonMiddleWindow}
    {S : PrintedSchedule L a} {k : Rank a}

def commonSplitUpperKey (l : Bool) (x : SplitUpperProbe k) :
    OrdinaryOutgoing k×PrintedFirstClassKey :=
  (x.1,(U.endpointPair l).firstClassKey S k x.1.1 x.1.2.symm x.2.1 x.2.2.1)

theorem commonAdjacentPattern_of_normal_keys (l : Bool) (F : Finset (SplitLowerProbe k))
    (G : Finset (SplitUpperProbe k)) (B : Option (PLift (k.1=0)×List Bool))
    (P : Option (OrdinaryPathWord k))
    (hLo : Injective (fun j : F=>j.1.2.1))
    (hHi : Injective (fun j : G=>commonSplitUpperKey (U:=U) (S:=S) l j.1)) :
    U.CommonAdjacentPattern S k l F G B P := by
  intro x y e
  rcases x with (x|x)|(x|x) <;> rcases y with (y|y)|(y|y) <;>
    simp only [commonAdjacentDataReq,commonAdjacentReq,ActualTypedSplitRequest.port,reduceCtorEq,
      commonAdjacentReservoir_upperPort,PrintedMixedSplitPort.incoming.injEq,
      PrintedMixedSplitPort.outgoing.injEq,PrintedSplitUpperPort.common.injEq,true_and] at e
  · rw [hLo e]
  · have hr : x.1.1=y.1.1 := Subtype.ext (Subtype.ext (x.1.1.2.symm.trans y.1.1.2))
    rw [hHi (Prod.ext hr e)]
  · have ex : x=y := Subtype.ext (Option.some.inj
      ((Option.mem_toFinset.mp x.2).symm.trans (Option.mem_toFinset.mp y.2)))
    rw [ex]
  · have ex : x=y := Subtype.ext (Option.some.inj
      ((Option.mem_toFinset.mp x.2).symm.trans (Option.mem_toFinset.mp y.2)))
    rw [ex]

end CommonMiddleWindow

namespace PrintedActualChartFiniteState
open CommonMiddleWindow
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a} {k : Rank a}
    {U : CommonMiddleWindow} {l : Bool}
    {x : Bool→Diagram (printedDiagramSpec S)}
    {F : Bool→RawReindexing (printedDiagramSpec S)}
    {W : Bool→List (PrintedRawFiniteRead L S)} {A : Finset (PrintedRawPairSource (a:=a))}

abbrev CommonSplitOldLower (A : Finset (PrintedRawPairSource (a:=a))) (k : Rank a) :=
  {i : A // i.1.rank.1+1=k.1}
abbrev CommonSplitOldUpper (A : Finset (PrintedRawPairSource (a:=a))) (k : Rank a) :=
  {i : A // k.1+1=i.1.rank.1}

def commonSplitLowerProbe
    (B : PrintedActualChartFiniteState (U.endpointPair l) S k x F W A)
    (d : (U.endpointPair l).ExactPairChart S k) (J : Bool→ℕ)
    (z : CommonSplitOldLower A k) : SplitLowerProbe k :=
  (⟨z.1.1.rank,z.2⟩,B.pick z.1.1.side z.1.1.rank z.1.1.index,
    occurrenceReadRaw (U.endpointPair l) S k ((U.endpointPair l).exactChartDiagram S k · d)
      (.bit z.1.1.side z.1.1.rank k z.2 (J z.1.1.side) z.1.1.index))

def commonSplitUpperProbe
    (B : PrintedActualChartFiniteState (U.endpointPair l) S k x F W A)
    (d : (U.endpointPair l).ExactPairChart S k) (J : Bool→ℕ)
    (z : CommonSplitOldUpper A k) : SplitUpperProbe k :=
  (⟨z.1.1.rank,z.2⟩,z.1.1.side,B.pick z.1.1.side z.1.1.rank z.1.1.index,
    occurrenceReadRaw (U.endpointPair l) S k ((U.endpointPair l).exactChartDiagram S k · d)
      (.bit z.1.1.side k z.1.1.rank z.2 z.1.1.index (J z.1.1.side)))

theorem commonSplitLowerProbe_agree
    (B : PrintedActualChartFiniteState (U.endpointPair l) S k x F W A)
    (hF : ∀ b r i,(F b).perm r i=i) (d : (U.endpointPair l).ExactPairChart S k) (J : Bool→ℕ)
    (eJ : ∀ b c,(U.endpointPair l).vertexOwner S k k b (J b)=(U.endpointPair l).vertexOwner S k k c (J c))
    (z w : CommonSplitOldLower A k)
    (e : (B.commonSplitLowerProbe d J z).2.1=(B.commonSplitLowerProbe d J w).2.1) :
    B.commonSplitLowerProbe d J z=B.commonSplitLowerProbe d J w := by
  rcases z with ⟨⟨⟨b,r,i⟩,hi⟩,h⟩
  rcases w with ⟨⟨⟨c,t,j⟩,hj⟩,h'⟩
  have er : r=t := occurrencePredUnique h h'
  subst t
  have eh : i=j := B.equal_picked_prefix_indices hF b c r ((lt_add_one _).trans_eq h) i j hi hj e
  subst j
  refine Prod.ext rfl (Prod.ext e ?_)
  exact (U.endpointPair l).commonSplit_chart_raw_lower_agree d J eJ r h b c i

theorem commonSplitUpperProbe_value_agree
    (B : PrintedActualChartFiniteState (U.endpointPair l) S k x F W A)
    (gap : PrintedWidthTwo (L:=L) a) (hF : ∀ b r i,(F b).perm r i=i)
    (d : (U.endpointPair l).ExactPairChart S k) (J : Bool→ℕ)
    (eJ : ∀ b c,(U.endpointPair l).vertexOwner S k k b (J b)=(U.endpointPair l).vertexOwner S k k c (J c))
    (hJ : ∀ b,(U.endpointPair l).splitCommonRaw S k b (J b))
    (z w : CommonSplitOldUpper A k)
    (e : commonSplitUpperKey (U:=U) (S:=S) l (B.commonSplitUpperProbe d J z)=
      commonSplitUpperKey (U:=U) (S:=S) l (B.commonSplitUpperProbe d J w)) :
    (B.commonSplitUpperProbe d J z).2.2.2=(B.commonSplitUpperProbe d J w).2.2.2 := by
  rcases z with ⟨⟨⟨b,r,i⟩,hi⟩,h⟩
  rcases w with ⟨⟨⟨c,t,j⟩,hj⟩,h'⟩
  have er : r=t := Subtype.ext (h.symm.trans h')
  subst t
  have eh := B.equal_picked_firstClassKeys gap hF b c r h.symm i j hi hj (congrArg Prod.snd e)
  exact (U.endpointPair l).commonSplit_chart_raw_upper_agree d J eJ hJ r h.symm b c i j eh

end PrintedActualChartFiniteState
end
end InvariantsUniversality.Chapter4.Interval

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
namespace PrintedActualChartFiniteState
open CommonMiddleWindow
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a} {k : Rank a}
    {U : CommonMiddleWindow} {l : Bool}
    {x : Bool→Diagram (printedDiagramSpec S)}
    {F : Bool→RawReindexing (printedDiagramSpec S)}
    {W : Bool→List (PrintedRawFiniteRead L S)} {A : Finset (PrintedRawPairSource (a:=a))}

theorem commonSplit_choose_probes
    (B : PrintedActualChartFiniteState (U.endpointPair l) S k x F W A)
    (gap : PrintedWidthTwo (L:=L) a) (hF : ∀ b r i,(F b).perm r i=i)
    (d : (U.endpointPair l).ExactPairChart S k) (J : Bool→ℕ)
    (eJ : ∀ b c,(U.endpointPair l).vertexOwner S k k b (J b)=(U.endpointPair l).vertexOwner S k k c (J c))
    (hJ : ∀ b,(U.endpointPair l).splitCommonRaw S k b (J b)) :
    ∃ (Lo : Finset (SplitLowerProbe k)) (Hi : Finset (SplitUpperProbe k)),
      Injective (fun i : Lo=>i.1.2.1) ∧
      Injective (fun j : Hi=>commonSplitUpperKey (U:=U) (S:=S) l j.1) ∧
      (∀ z : CommonSplitOldLower A k,B.commonSplitLowerProbe d J z∈Lo) ∧
      (∀ z : CommonSplitOldUpper A k,∃ j : Hi,
        commonSplitUpperKey (U:=U) (S:=S) l (B.commonSplitUpperProbe d J z)=
          commonSplitUpperKey (U:=U) (S:=S) l j.1 ∧
        (B.commonSplitUpperProbe d J z).2.2.2=j.1.2.2.2) := by
  let : Fintype (CommonSplitOldLower A k) := Fintype.ofFinite _
  let : Fintype (CommonSplitOldUpper A k) := Fintype.ofFinite _
  let low := B.commonSplitLowerProbe d J
  let up := B.commonSplitUpperProbe d J
  let Lo := Finset.univ.image low
  let key := commonSplitUpperKey (U:=U) (S:=S) (k:=k) l
  let K := Finset.univ.image (key∘up)
  have repr (u : K) : ∃ j : CommonSplitOldUpper A k,key (up j)=u.1 := by
    obtain ⟨j,_,e⟩ := Finset.mem_image.mp u.2
    exact ⟨j,e⟩
  let g (u : K) := up (repr u).choose
  let Hi := Finset.univ.image g
  refine ⟨Lo,Hi,?_,?_,fun z=>Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩,?_⟩
  · intro i j e
    obtain ⟨z,_,hz⟩ := Finset.mem_image.mp i.2
    obtain ⟨w,_,hw⟩ := Finset.mem_image.mp j.2
    have hm : (low z).2.1=(low w).2.1 := (congrArg (fun i : SplitLowerProbe k=>i.2.1) hz).trans
      (e.trans ((congrArg (fun i : SplitLowerProbe k=>i.2.1) hw).symm))
    exact Subtype.ext (hz.symm.trans ((B.commonSplitLowerProbe_agree hF d J eJ z w hm).trans hw))
  · intro i j e
    obtain ⟨z,_,hz⟩ := Finset.mem_image.mp i.2
    obtain ⟨w,_,hw⟩ := Finset.mem_image.mp j.2
    have eq : z=w := Subtype.ext (((repr z).choose_spec).symm.trans
      ((congrArg key hz).trans (e.trans ((congrArg key hw).symm.trans ((repr w).choose_spec)))))
    exact Subtype.ext (hz.symm.trans (eq ▸ hw))
  · intro z
    let w : K := ⟨key (up z),Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩⟩
    let v : Hi := ⟨g w,Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩⟩
    have hv : key (up z)=key v.1 := (repr w).choose_spec.symm
    exact ⟨v,hv,B.commonSplitUpperProbe_value_agree gap hF d J eJ hJ z (repr w).choose hv⟩

end PrintedActualChartFiniteState
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedActualChartFiniteState.commonSplit_choose_probes

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section

def PrintedRawFiniteRead.readSpan {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {S : PrintedSchedule L a} : PrintedRawFiniteRead L S→ℕ
  | .base _ _ _ _ i _=>i+1
  | .path _ _ _ _ n _ _=>n+1
  | .bit ..=>0

def completeTableauWord {X : Type*} (d : ℕ) (f : ℕ→X) : List X := List.ofFn fun i : Fin d=>f i

theorem completeTableauWord_reads {X : Type*} (d : ℕ) (f y : ℕ→X)
    (h : y∈printedFiniteWordCylinder (completeTableauWord d f)) (i : ℕ) (hi : i<d) :
    y i=f i := by
  let Y : Fin d→X := fun i=>f i
  have h' : i<(List.ofFn Y).length := by rw [List.length_ofFn]; exact hi
  exact (h ⟨i,h'⟩).trans (List.getElem_ofFn (f:=Y) h')

theorem List.map_entry_le_foldMax {X : Type*} (A : List X) (f : X→ℕ) (x : X) (h : x∈A) :
    f x≤(A.map f).foldr max 0 := by
  induction A with
  | nil => simp at h
  | cons y A ih =>
    rcases List.mem_cons.mp h with rfl|hh
    · exact le_max_left _ _
    · exact (ih hh).trans (le_max_right _ _)

namespace PrintedActualChartFiniteState
open CommonMiddleWindow
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a} {k : Rank a}
    {U : CommonMiddleWindow} {l : Bool}
    {x : Bool→Diagram (printedDiagramSpec S)}
    {F : Bool→RawReindexing (printedDiagramSpec S)}
    {W : Bool→List (PrintedRawFiniteRead L S)} {A : Finset (PrintedRawPairSource (a:=a))}

def commonSplitReferencePath (B : PrintedActualChartFiniteState (U.endpointPair l) S k x F W A)
    (d : (U.endpointPair l).ExactPairChart S k) (J : Bool→ℕ) (hr : IsSuccLimit k.1) : ℕ→ℕ :=
  let M := B.packet.installedReindex (U.endpointPair l) S k false
  M.inverse.paths k hr (scheduleLadder L k hr) (S.words k) (scheduleShape_limit S k hr)
    (occurrenceReadRaw (U.endpointPair l) S k ((U.endpointPair l).exactChartDiagram S k · d)
      (.path false k hr (J false)))

theorem commonSplitReferencePath_matches (B : PrintedActualChartFiniteState (U.endpointPair l) S k x F W A)
    (hF : ∀ b r i,(F b).perm r i=i) (d : (U.endpointPair l).ExactPairChart S k) (J : Bool→ℕ)
    (eJ : ∀ b c,(U.endpointPair l).vertexOwner S k k b (J b)=(U.endpointPair l).vertexOwner S k k c (J c))
    (hr : IsSuccLimit k.1) (b : Bool) (n m : ℕ)
    (hOld : (⟨b,(scheduleLadder L k hr n).1,m⟩ : PrintedRawPairSource)∈A)
    (hVal : prefixRead n (S.words k n) (occurrenceReadRaw (U.endpointPair l) S k
      ((U.endpointPair l).exactChartDiagram S k · d) (.path b k hr (J b)))=m) :
    prefixRead n (S.words k n) (B.commonSplitReferencePath d J hr)=B.pick b (scheduleLadder L k hr n).1 m := by
  let q := (scheduleLadder L k hr n).1
  let M := B.packet.installedReindex (U.endpointPair l) S k false
  have e := M.inverse.path k hr (scheduleLadder L k hr) (S.words k) (scheduleShape_limit S k hr)
    (occurrenceReadRaw (U.endpointPair l) S k ((U.endpointPair l).exactChartDiagram S k · d)
      (.path false k hr (J false))) n
  change prefixRead n (S.words k n) (B.commonSplitReferencePath d J hr)=
    (M.perm q).symm (prefixRead n (S.words k n) (occurrenceReadRaw (U.endpointPair l) S k
      ((U.endpointPair l).exactChartDiagram S k · d) (.path false k hr (J false)))) at e
  have ePerm : M.perm q=(B.packet.installedReindex (U.endpointPair l) S k b).perm q := by
    cases b
    · rfl
    · exact B.packet.installedReindex_prefix (U.endpointPair l) S k q (scheduleLadder L k hr n).2
  rw [e,(U.endpointPair l).commonSplit_chart_raw_path_agree d J eJ hr false b,hVal,ePerm]
  exact (Equiv.symm_apply_eq _).mpr (B.picked_perm_eq hF b q m hOld).symm

end PrintedActualChartFiniteState
end
end InvariantsUniversality.Chapter4.Interval
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
namespace PrintedActualChartFiniteState
open CommonMiddleWindow
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a} {k : Rank a}
    {U : CommonMiddleWindow}
    {F : Bool→RawReindexing (printedDiagramSpec S)}
    {W : Bool→List (PrintedRawFiniteRead L S)} {A : Finset (PrintedRawPairSource (a:=a))}

theorem actual_commonSplit_provides_scores
    (M : ActualMasterBank U S k) (l : Bool)
    (B : PrintedActualChartFiniteState (U.endpointPair l) S k (M.adjacentDiagram l) F W A)
    (gap : PrintedWidthTwo (L:=L) a) (hF : ∀ b r i,(F b).perm r i=i)
    (d : (U.endpointPair l).ExactPairChart S k) (J : Bool→ℕ)
    (eJ : ∀ b c,(U.endpointPair l).vertexOwner S k k b (J b)=(U.endpointPair l).vertexOwner S k k c (J c))
    (hJ : ∀ b,(U.endpointPair l).splitCommonRaw S k b (J b))
    (hZ : ∀ b R,R∈W b→R.targetHolds ((U.endpointPair l).exactChartDiagram S k b d))
    (w : (scheduleNode S k).physicalParent)
    (all : ∀ (v : PrintedSplitRole) (p : (scheduleNode S k).physicalParent)
      (G : Finset (ActualTypedSplitRequest U k v)),
      Injective (fun t : G=>t.1.port S)→
      ∀ N,∃ n≥N,∀ t : G,M (t.1.site p n)∈t.1.openTest p n) :
    ∀ N : Finset ℕ, ∃ i : Bool→ℕ, i false∉N ∧
      (∀ b,(actualPairRankPosition S (U.endpointPair l) k k b ((F b).perm k (i b))).1=w) ∧
      (∃ n,∀ b,((U.endpointPair l).splitDigitRaw S k b ((F b).perm k (i b))).1=Sum.inl n) ∧
      ∀ b,PrintedSingleRawPortScores B ((U.endpointPair l).exactChartDiagram S k · d) b k (J b) (i b) := by
  let P := U.endpointPair l
  let z := (P.exactChartDiagram S k · d)
  let depth := ((W false++W true).map PrintedRawFiniteRead.readSpan).foldr max 0
  have hbnd (b : Bool) (Q : PrintedRawFiniteRead L S) (hQ : Q∈W b) : Q.readSpan≤depth :=
    List.map_entry_le_foldMax _ _ _ (by
      cases b
      · exact List.mem_append_left _ hQ
      · exact List.mem_append_right _ hQ)
  let BW : Option (PLift (k.1=0)×List Bool) :=
    if h : k.1=0 then some (⟨h⟩,completeTableauWord depth (occurrenceReadRaw P S k z (.base false k h (J false))))
    else none
  let PW : Option (OrdinaryPathWord k) :=
    if h : IsSuccLimit k.1 then some (⟨h⟩,completeTableauWord depth (B.commonSplitReferencePath d J h))
    else none
  obtain ⟨Lo,Hi,hLo,hHi,hLower,hUpper⟩ := B.commonSplit_choose_probes gap hF d J eJ hJ
  intro N
  obtain ⟨n,hOff, hPos,hL,hU,hB,hP⟩ := commonAdjacent_split_realizes gap M l w N Lo Hi BW PW
    (commonAdjacentPattern_of_normal_keys l Lo Hi BW PW hLo hHi) all
  let i (b : Bool) := (U.commonAdjacentReservoir l b).raw U S k w n
  refine ⟨i,hOff,(fun b=>by rw [hF]; exact (hPos b).1),
    ⟨n,fun b=>by rw [hF]; exact (hPos b).2⟩,fun b=>⟨?_,?_,?_,?_⟩⟩
  · intro h0 src j v hW
    let w₀ := completeTableauWord depth (occurrenceReadRaw P S k z (.base false k h0 (J false)))
    have hw : ((⟨h0⟩,w₀) : PLift (k.1=0)×List Bool)∈BW.toFinset := by
      simp [BW,dite_eq_left h0,w₀]
    have hd : j<depth := hbnd b (.base k h0 src (J b) j v) hW
    have E := completeTableauWord_reads depth _ _ (hB b ⟨(⟨h0⟩,w₀),hw⟩) j hd
    have Hz : occurrenceReadRaw P S k z (.base b k h0 (J b)) j=v := hZ b _ hW
    exact E.trans ((congrFun (P.commonSplit_chart_raw_base_agree d J eJ h0 false b) j).trans Hz)
  · intro hlim src n u m hW hm
    let w₀ := completeTableauWord depth (B.commonSplitReferencePath d J hlim)
    have hw : ((⟨hlim⟩,w₀) : OrdinaryPathWord k)∈PW.toFinset := by
      simp [PW,dite_eq_left hlim,w₀]
    have hd : n+1≤depth := hbnd b (.path k hlim src (J b) n u m) hW
    have H : ∀ j : Fin (n+1),
        occurrenceReadRaw P S k (M.adjacentDiagram l) (.path b k hlim (i b)) j =
          B.commonSplitReferencePath d J hlim j := by
      intro j
      exact completeTableauWord_reads depth _ _ (hP b ⟨(⟨hlim⟩,w₀),hw⟩) j (j.2.trans_le hd)
    have E : prefixRead n (S.words k n) (occurrenceReadRaw P S k (M.adjacentDiagram l) (.path b k hlim (i b))) =
        prefixRead n (S.words k n) (B.commonSplitReferencePath d J hlim) :=
      congrArg (S.words k n) (funext H)
    exact E.trans (B.commonSplitReferencePath_matches hF d J eJ hlim b n m hm (hZ b _ hW))
  · intro q h y hy
    obtain ⟨j,hj,hEqual⟩ := List.mem_map.mp hy
    let z' : CommonSplitOldLower A k :=
      ⟨⟨⟨b,q,j⟩,(mem_oldIndices b q j).mp (Finset.mem_toList.mp hj)⟩,h⟩
    have e := hL b ⟨B.commonSplitLowerProbe d J z',hLower z'⟩
    rw [←hEqual]
    exact e
  · intro r h y hy
    obtain ⟨j,hj,hEqual⟩ := List.mem_map.mp hy
    let z' : CommonSplitOldUpper A k :=
      ⟨⟨⟨b,r,j⟩,(mem_oldIndices b r j).mp (Finset.mem_toList.mp hj)⟩,h⟩
    obtain ⟨t,hClass,hValue⟩ := hUpper z'
    rcases t with ⟨⟨⟨r',h'⟩,c,j',v⟩,ht⟩
    have er : r=r' := congrArg (fun q : OrdinaryOutgoing k×PrintedFirstClassKey=>q.1.1) hClass
    subst r'
    have hK : (U.endpointPair l).firstClassKey S k r h.symm b (B.pick b r j)=
        (U.endpointPair l).firstClassKey S k r h.symm c j' := congrArg Prod.snd hClass
    have e := hU b ⟨⟨⟨r,h⟩,c,j',v⟩,ht⟩ (B.pick b r j) hK
    rw [←hEqual]
    exact e.trans hValue.symm

end PrintedActualChartFiniteState
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedActualChartFiniteState.actual_commonSplit_provides_scores

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
namespace PrintedActualChartFiniteState
open CommonMiddleWindow
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a} {k : Rank a}
    {P : PairWindowSpec} {x : Bool→Diagram (printedDiagramSpec S)}
    {F : Bool→RawReindexing (printedDiagramSpec S)}
    {W : Bool→List (PrintedRawFiniteRead L S)} {A : Finset (PrintedRawPairSource (a:=a))}

theorem commonSplit_targetOwner_of_physical_parent
    (B : PrintedActualChartFiniteState P S k x F W A)
    (w : (scheduleNode S k).physicalParent) (J : Bool→ℕ) (j : ℕ)
    (hParent : ∀ b, ∀ p : ParentSpec k,(scheduleNode S k).parent=some p →
      B.packet.stableVertex P S k p.rank.1 b ((scheduleNode S k).physicalParentCode w) (p.parent (J b)))
    (hJ : ∀ b,(P.splitDigitRaw S k b (J b)).1=Sum.inl j) :
    ∀ b c,P.vertexOwner S k k b (J b)=P.vertexOwner S k k c (J c) := by
  have hKey (b c : Bool) : pairRawParentKey P S k k b (J b)=pairRawParentKey P S k k c (J c) := by
    unfold pairRawParentKey
    change (scheduleNode S k).physicalParentCode
      ((scheduleNode S k).pairPosition (P.childAt k k b) (J b)).1 =
      (scheduleNode S k).physicalParentCode
        ((scheduleNode S k).pairPosition (P.childAt k k c) (J c)).1
    rw [NodeChart.pairPosition_parentSlot,NodeChart.pairPosition_parentSlot]
    match hp : (scheduleNode S k).parent with
    | none =>
      have e (N : NodeChart k) (he : N.parent=none) (i j : ℕ) :
          N.physicalParentCode (N.parentSlot i)=N.physicalParentCode (N.parentSlot j) := by
        cases N
        · rfl
        · rfl
        · simp [NodeChart.parent] at he
      exact e _ hp _ _
    | some p =>
      rw [NodeChart.parentSlot_isParent _ hp,NodeChart.parentSlot_isParent _ hp]
      have hb := hParent b p hp B.packet (fun _=>Finset.Subset.refl _)
      have hc := hParent c p hp B.packet (fun _=>Finset.Subset.refl _)
      rw [←hb,←hc]
      have e := B.packet.installedReindex_prefix P S k p.rank.1 p.rank.2
      cases b <;> cases c <;> simp [e]
  intro b c
  have h := (scheduleNode S k).physicalParentCode.injective (hKey b c)
  simp [PairWindowSpec.vertexOwner,hJ b,hJ c,h]


end PrintedActualChartFiniteState
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedActualChartFiniteState.commonSplit_targetOwner_of_physical_parent


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
namespace PrintedActualChartFiniteState
open CommonMiddleWindow IndependentMatching
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a} {k : Rank a}
    {P : PairWindowSpec} {x : Bool→Diagram (printedDiagramSpec S)}
    {F : Bool→RawReindexing (printedDiagramSpec S)}
    {W : Bool→List (PrintedRawFiniteRead L S)} {A : Finset (PrintedRawPairSource (a:=a))}

def actualSingleReferencePath (B : PrintedActualChartFiniteState P S k x F W A)
    (d : P.ExactPairChart S k) (b : Bool) (r : Rank a) (J : ℕ) (hr : IsSuccLimit r.1) : ℕ→ℕ :=
  let M := B.packet.installedReindex P S k b
  M.inverse.paths r hr (scheduleLadder L r hr) (S.words r) (scheduleShape_limit S r hr)
    (occurrenceReadRaw P S k (P.exactChartDiagram S k · d) (.path b r hr J))

theorem actualSingleReferencePath_matches
    (B : PrintedActualChartFiniteState P S k x F W A) (hF : ∀ b r i,(F b).perm r i=i)
    (d : P.ExactPairChart S k) (b : Bool) (r : Rank a) (J : ℕ) (hr : IsSuccLimit r.1) (n m : ℕ)
    (hOld : (⟨b,(scheduleLadder L r hr n).1,m⟩ : PrintedRawPairSource)∈A)
    (hVal : prefixRead n (S.words r n) (occurrenceReadRaw P S k (P.exactChartDiagram S k · d) (.path b r hr J))=m) :
    prefixRead n (S.words r n) (B.actualSingleReferencePath d b r J hr)=B.pick b (scheduleLadder L r hr n).1 m := by
  let q := (scheduleLadder L r hr n).1
  let M := B.packet.installedReindex P S k b
  have e := M.inverse.path r hr (scheduleLadder L r hr) (S.words r) (scheduleShape_limit S r hr)
    (occurrenceReadRaw P S k (P.exactChartDiagram S k · d) (.path b r hr J)) n
  change prefixRead n (S.words r n) (B.actualSingleReferencePath d b r J hr) =
    (M.perm q).symm (prefixRead n (S.words r n)
      (occurrenceReadRaw P S k (P.exactChartDiagram S k · d) (.path b r hr J))) at e
  rw [e,hVal]
  exact (Equiv.symm_apply_eq _).mpr (B.picked_perm_eq hF b q m hOld).symm

/-- Exact original finite one-sided score conditions follow from
one ordinary physical pattern and its same-slot payload word. The
caller specifies which typed reservoir supplies the score. -/
theorem printedActualScores_of_ordinary_physical_trial
    {U : CommonMiddleWindow} (M : ActualMasterBank U S k) (l b : Bool)
    (B : PrintedActualChartFiniteState (U.endpointPair l) S k (M.adjacentDiagram l) F W A)
    (hF : ∀ b r i,(F b).perm r i=i)
    (d : (U.endpointPair l).ExactPairChart S k) (r : Rank a) (J : ℕ)
    (hZ : ∀ Q∈W b,Q.targetHolds ((U.endpointPair l).exactChartDiagram S k b d))
    (V : ℕ→Prop)
    (H : ∀ (Q : OrdinaryVertexPattern r) (K : Option (PrefixPayloadWord r)),
      ∃ i,V i ∧ U.OrdinaryVertexRealizes S k M l b Q i ∧
        ∀ w : K.toFinset,M.readFields.payload r w.1.1.down (Quot.mk _ (l,b,i))∈printedFiniteWordCylinder w.1.2) :
    ∃ i,V i ∧ PrintedSingleRawPortScores B ((U.endpointPair l).exactChartDiagram S k · d) b r J i := by
  let P := U.endpointPair l
  let z := (P.exactChartDiagram S k · d)
  let depth := ((W b).map PrintedRawFiniteRead.readSpan).foldr max 0
  have hbnd (Q : PrintedRawFiniteRead L S) (hQ : Q∈W b) : Q.readSpan≤depth :=
    List.map_entry_le_foldMax _ _ _ hQ
  let BW : Option (PrefixPayloadWord r) :=
    if h : r.1=0 then some (⟨h⟩,completeTableauWord depth (occurrenceReadRaw P S k z (.base b r h J))) else none
  let PW : Option (OrdinaryPathWord r) :=
    if h : IsSuccLimit r.1 then some (⟨h⟩,completeTableauWord depth (B.actualSingleReferencePath d b r J h)) else none
  let IL := {i : A // i.1.side=b ∧ i.1.rank.1+1=r.1}
  let IU := {i : A // i.1.side=b ∧ r.1+1=i.1.rank.1}
  let : Fintype IL := Fintype.ofFinite _
  let : Fintype IU := Fintype.ofFinite _
  let lo (i : IL) : OrdinaryIncoming r×ℕ :=
    (⟨i.1.1.rank,i.2.2⟩,B.pick b i.1.1.rank i.1.1.index)
  let lv (i : IL) : Bool :=
    occurrenceReadRaw P S k z (.bit b i.1.1.rank r i.2.2 J i.1.1.index)
  let up (i : IU) : OrdinaryOutgoing r×ℕ :=
    (⟨i.1.1.rank,i.2.2⟩,B.pick b i.1.1.rank i.1.1.index)
  let uv (i : IU) : Bool :=
    occurrenceReadRaw P S k z (.bit b r i.1.1.rank i.2.2 i.1.1.index J)
  have hl : Injective lo := by
    intro i j e
    rcases i with ⟨⟨⟨si,qi,i⟩,hi⟩,⟨hsi,hqi⟩⟩
    rcases j with ⟨⟨⟨sj,qj,j⟩,hj⟩,⟨hsj,hqj⟩⟩
    have er : qi=qj := occurrencePredUnique hqi hqj
    change si=b at hsi
    change sj=b at hsj
    subst qj si sj
    have E := congrArg Prod.snd e
    have e' := B.pick_injOn_oldIndices b qi ((mem_oldIndices b qi i).2 hi)
      ((mem_oldIndices b qi j).2 hj) E
    subst j
    rfl
  have hu : Injective up := by
    intro i j e
    rcases i with ⟨⟨⟨si,qi,i⟩,hi⟩,⟨hsi,hqi⟩⟩
    rcases j with ⟨⟨⟨sj,qj,j⟩,hj⟩,⟨hsj,hqj⟩⟩
    have er : qi=qj := Subtype.ext (hqi.symm.trans hqj)
    change si=b at hsi
    change sj=b at hsj
    subst qj si sj
    have E := congrArg Prod.snd e
    have e' := B.pick_injOn_oldIndices b qi ((mem_oldIndices b qi i).2 hi)
      ((mem_oldIndices b qi j).2 hj) E
    subst j
    rfl
  obtain ⟨LL,VL,hLL⟩ := descendFiniteProbes (Finset.univ : Finset IL).toList lo lv
    (fun i _ j _ e=>congrArg lv (hl e))
  obtain ⟨UU,VU,hUU⟩ := descendFiniteProbes (Finset.univ : Finset IU).toList up uv
    (fun i _ j _ e=>congrArg uv (hu e))
  let Q : OrdinaryVertexPattern r := ⟨LL,VL,UU,VU,PW⟩
  obtain ⟨i,hi,⟨hL,hU,hP⟩,hB⟩ := H Q BW
  refine ⟨i,hi,⟨?_,?_,?_,?_⟩⟩
  · intro h0 src j v hW
    let w₀ := completeTableauWord depth (occurrenceReadRaw P S k z (.base b r h0 J))
    have hw : ((⟨h0⟩,w₀) : PrefixPayloadWord r)∈BW.toFinset := by simp [BW,dite_eq_left h0,w₀]
    have hd : j<depth := hbnd (.base r h0 src J j v) hW
    rw [M.adjacent_rawPayload]
    exact (completeTableauWord_reads depth _ _ (hB ⟨(⟨h0⟩,w₀),hw⟩) j hd).trans (hZ _ hW)
  · intro hlim src n u m hW hm
    let w₀ := completeTableauWord depth (B.actualSingleReferencePath d b r J hlim)
    have hw : ((⟨hlim⟩,w₀) : OrdinaryPathWord r)∈PW.toFinset := by simp [PW,dite_eq_left hlim,w₀]
    have hd : n+1≤depth := hbnd (.path r hlim src J n u m) hW
    have H : ∀ j : Fin (n+1), M.readFields.rawPath r hlim l b i j=B.actualSingleReferencePath d b r J hlim j :=
      fun j=>completeTableauWord_reads depth _ _ (hP ⟨(⟨hlim⟩,w₀),hw⟩) j (j.2.trans_le hd)
    have E : occurrenceReadRaw P S k (M.adjacentDiagram l) (.path b r hlim i)=
        M.readFields.rawPath r hlim l b i := by
      rw [M.adjacent_rawPath]
      cases l <;> cases b <;> rfl
    rw [E]
    exact (congrArg (S.words r n) (funext H)).trans
      (B.actualSingleReferencePath_matches hF d b r J hlim n m hm (hZ _ hW))
  · intro q h p hp
    obtain ⟨j,hj,he⟩ := List.mem_map.mp hp
    let z' : IL := ⟨⟨⟨b,q,j⟩,(mem_oldIndices b q j).mp (Finset.mem_toList.mp hj)⟩,rfl,h⟩
    obtain ⟨hz,e⟩ := hLL z' (Finset.mem_toList.mpr (Finset.mem_univ _))
    rw [←he,M.adjacent_rawBit]
    exact (hL ⟨lo z',hz⟩).trans e
  · intro q h p hp
    obtain ⟨j,hj,he⟩ := List.mem_map.mp hp
    let z' : IU := ⟨⟨⟨b,q,j⟩,(mem_oldIndices b q j).mp (Finset.mem_toList.mp hj)⟩,rfl,h⟩
    obtain ⟨hz,e⟩ := hUU z' (Finset.mem_toList.mpr (Finset.mem_univ _))
    rw [←he,M.adjacent_rawBit]
    exact (hU ⟨up z',hz⟩).trans e

end PrintedActualChartFiniteState
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedActualChartFiniteState.printedActualScores_of_ordinary_physical_trial

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option linter.style.haveILetI false
namespace CommonMiddleWindow
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {U : CommonMiddleWindow}
    {S : PrintedSchedule L a} {k : Rank a} {l b : Bool}
def singleReservoirSplitRequest (R : ActualSplitTrialReservoir U l b)
    (F : OrdinaryVertexPattern k) (B : Option (EndpointSplitPayloadWord k)) (x : EndpointSplitSlots F B) :
    ActualTypedSplitRequest U k R.role :=
  ⟨l,b,R,rfl,endpointSplitDemand F B x⟩

theorem singleReservoirSplitRequest_port_injective (R : ActualSplitTrialReservoir U l b)
    (hP : ∀ (r : Rank a) (h : r.1=k.1+1), Injective (R.upperPort S k r h))
    (F : OrdinaryVertexPattern k) (B : Option (EndpointSplitPayloadWord k)) :
    Injective (fun x=>(singleReservoirSplitRequest R F B x).port S) := by
  intro x y e
  rcases x with ((x | x) | x) | x <;> rcases y with ((y | y) | y) | y <;>
    simp only [singleReservoirSplitRequest,endpointSplitDemand,ActualTypedSplitRequest.port,reduceCtorEq,
      PrintedMixedSplitPort.incoming.injEq,PrintedMixedSplitPort.outgoing.injEq] at e
  · have hq : x.1.1.1=y.1.1.1 := occurrencePredUnique x.1.1.2 y.1.1.2
    exact congrArg (fun t=>Sum.inl (Sum.inl (Sum.inl t)))
      (Subtype.ext (Prod.ext (Subtype.ext hq) e))
  · have hr : x.1.1.1=y.1.1.1 := Subtype.ext (x.1.1.2.symm.trans y.1.1.2)
    have E : R.upperPort S k x.1.1.1 x.1.1.2.symm x.1.2=
        R.upperPort S k x.1.1.1 x.1.1.2.symm y.1.2 := by
      have h (r t : Rank a) (ha : r.1=k.1+1) (hb : t.1=k.1+1) (i j : ℕ) (hh : r=t)
          (he : R.upperPort S k r ha i=
            R.upperPort S k t hb j) :
          R.upperPort S k r ha i=
            R.upperPort S k r ha j := by
        subst t
        exact he
      exact h _ _ _ _ _ _ hr e
    exact congrArg (fun t=>Sum.inl (Sum.inl (Sum.inr t)))
      (Subtype.ext (Prod.ext (Subtype.ext hr)
        (hP _ _ E)))
  · have e' : x=y := Subtype.ext (Option.some.inj
      ((Option.mem_toFinset.mp x.2).symm.trans (Option.mem_toFinset.mp y.2)))
    rw [e']
  · have e' : x=y := Subtype.ext (Option.some.inj
      ((Option.mem_toFinset.mp x.2).symm.trans (Option.mem_toFinset.mp y.2)))
    rw [e']

theorem singleReservoirSplitRealizes_of_all_requests (R : ActualSplitTrialReservoir U l b)
    (hP : ∀ (r : Rank a) (h : r.1=k.1+1), Injective (R.upperPort S k r h))
    (A : ActualMasterBank U S k) (p : (scheduleNode S k).physicalParent)
    (F : OrdinaryVertexPattern k) (B : Option (EndpointSplitPayloadWord k)) (N : ℕ)
    (all : ∀ (v : PrintedSplitRole) (p : (scheduleNode S k).physicalParent)
      (G : Finset (ActualTypedSplitRequest U k v)),
      Injective (fun t : G=>t.1.port S)→
      ∀ N,∃ n≥N,∀ t : G,A (t.1.site p n)∈t.1.openTest p n) :
    ∃ n≥N, let j := R.raw U S k p n
      U.OrdinaryVertexRealizes S k A l b F j ∧
        ∀ w : B.toFinset,A.readFields.payload k w.1.1.down (Quot.mk _ (l,b,j))∈printedFiniteWordCylinder w.1.2 := by
  let f := singleReservoirSplitRequest R F B
  let G := Finset.univ.image f
  have hG : Injective (fun t : G=>t.1.port S) := by
    intro t w e
    obtain ⟨x,_,hx⟩ := Finset.mem_image.mp t.2
    obtain ⟨y,_,hy⟩ := Finset.mem_image.mp w.2
    have hxy : x=y := singleReservoirSplitRequest_port_injective R hP F B
      ((congrArg (ActualTypedSplitRequest.port S) hx).trans
        (e.trans ((congrArg (ActualTypedSplitRequest.port S) hy).symm)))
    exact Subtype.ext (hx.symm.trans (hxy ▸ hy))
  obtain ⟨n,hn,h⟩ := all R.role p G hG N
  have h' (x : EndpointSplitSlots F B) : A ((f x).site p n)∈(f x).openTest p n :=
    h ⟨f x,Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩⟩
  refine ⟨n,hn,⟨fun j=>?_,fun j=>?_,fun j=>?_⟩,fun w=>?_⟩
  · exact h' (.inl (.inl (.inl j)))
  · exact h' (.inl (.inl (.inr j)))
  · rw [R.actualMaster_path_reads A p n j.1.1.down]
    exact h' (.inl (.inr j))
  · exact h' (.inr w)


theorem ActualSplitTrialReservoir.upperPort_inj_of_private
    (R : ActualSplitTrialReservoir U l b) (hR : R.role≠.common l)
    (r : Rank a) (hr : r.1=k.1+1) : Injective (R.upperPort S k r hr) := by
  cases R with
  | commonEndpoint => exact (hR rfl).elim
  | commonMiddle => exact (hR rfl).elim
  | middleD =>
    intro i j e
    apply (U.middleSuccessorPosition S k r hr _).injective
    apply U.bitRow_jointInjective (scheduleNode S r).physicalParentCode
    exact PrintedSplitUpperPort.middleD.inj e
  | endpointPrivate he =>
    intro i j e
    apply (U.endpointSuccessorPosition S k r hr _).injective
    apply U.endpointRow_jointInjective _ (scheduleNode S r).physicalParentCode
    exact (PrintedSplitUpperPort.endpointPrivate.inj e).2

def privateAdjacentReservoir (U : CommonMiddleWindow) :
    ∀ l b : Bool,(U.endpointPair l).privatePart b=true→ActualSplitTrialReservoir U l b
  | false,false,h=>.endpointPrivate false h
  | false,true,_=>.middleD false
  | true,false,_=>.middleD true
  | true,true,h=>.endpointPrivate true h

@[simp] theorem privateAdjacentReservoir_role (U : CommonMiddleWindow) (l b : Bool)
    (h : (U.endpointPair l).privatePart b=true) :
    (U.privateAdjacentReservoir l b h).role≠.common l := by cases l <;> cases b <;> simp [privateAdjacentReservoir,ActualSplitTrialReservoir.role]

theorem rawEndpointPrivateSplit_position (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k : Rank a) (l : Bool) (he : (U.endpointPair l).privatePart l=true)
    (p : (scheduleNode S k).physicalParent) (n : ℕ) :
    (actualPairRankPosition S (U.endpointPair l) k k l (U.rawEndpointPrivateSplit S k l he p n)).1=p ∧
    ((U.endpointPair l).splitDigitRaw S k l (U.rawEndpointPrivateSplit S k l he p n)).1=.inr n := by
  have h := (U.endpointSplitPosition S k l).apply_symm_apply (p,⟨.inr n,he⟩)
  exact ⟨congrArg Prod.fst h,congrArg (fun d=>d.2.1) h⟩

theorem rawMiddlePrivateSplit_position (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k : Rank a) (l : Bool) (p : (scheduleNode S k).physicalParent) (n : ℕ) :
    (actualPairRankPosition S (U.endpointPair l) k k (!l) (U.rawMiddlePrivateSplit S k l p n)).1=p ∧
    ((U.endpointPair l).splitDigitRaw S k (!l) (U.rawMiddlePrivateSplit S k l p n)).1=.inr (Equiv.natSumNatEquivNat (.inr n)) := by
  have h := (U.middleSplitPosition S k l).apply_symm_apply (p,.inr (.inr n))
  constructor
  · exact congrArg Prod.fst h
  · have hv := congrArg (fun d => ((if l then middleRightSplitView else middleLeftSplitView) d.2).1) h
    cases l
    · let hp : (U.leftPair.childAt k k true).Digit=SplitChildDigit (U.leftPair.privatePart true) :=
        congrArg PairChildSpec.Digit (show U.leftPair.childAt k k true=.split (U.leftPair.privatePart true) by simp [PairWindowSpec.childAt])
      let x := (actualPairRankPosition S U.leftPair k k true (U.rawMiddlePrivateSplit S k false p n)).2
      change (middleLeftSplitView (middleLeftSplitView.symm
        (Equiv.cast (hp.trans (congrArg SplitChildDigit U.leftMiddlePrivate)) x))).1=.inr (Equiv.natSumNatEquivNat (.inr n)) at hv
      rw [Equiv.apply_symm_apply] at hv
      exact (splitCast_true_value hp U.leftMiddlePrivate x).symm.trans hv
    · let hp : (U.rightPair.childAt k k false).Digit=SplitChildDigit (U.rightPair.privatePart false) :=
        congrArg PairChildSpec.Digit (show U.rightPair.childAt k k false=.split (U.rightPair.privatePart false) by simp [PairWindowSpec.childAt])
      let x := (actualPairRankPosition S U.rightPair k k false (U.rawMiddlePrivateSplit S k true p n)).2
      change (middleRightSplitView (middleRightSplitView.symm
        (Equiv.cast (hp.trans (congrArg SplitChildDigit U.rightMiddlePrivate)) x))).1=.inr (Equiv.natSumNatEquivNat (.inr n)) at hv
      rw [Equiv.apply_symm_apply] at hv
      exact (splitCast_true_value hp U.rightMiddlePrivate x).symm.trans hv

theorem privateAdjacentReservoir_position (l b : Bool) (he : (U.endpointPair l).privatePart b=true)
    (p : (scheduleNode S k).physicalParent) (n : ℕ) :
    (actualPairRankPosition S (U.endpointPair l) k k b ((U.privateAdjacentReservoir l b he).raw U S k p n)).1=p ∧
    ∃ m,((U.endpointPair l).splitDigitRaw S k b ((U.privateAdjacentReservoir l b he).raw U S k p n)).1=.inr m := by
  rcases l <;> rcases b
  · have h := U.rawEndpointPrivateSplit_position S k false he p n
    exact ⟨h.1,_,h.2⟩
  · have h := U.rawMiddlePrivateSplit_position S k false p n
    exact ⟨h.1,_,h.2⟩
  · have h := U.rawMiddlePrivateSplit_position S k true p n
    exact ⟨h.1,_,h.2⟩
  · have h := U.rawEndpointPrivateSplit_position S k true he p n
    exact ⟨h.1,_,h.2⟩

theorem privateAdjacentReservoir_inj (l b : Bool) (he : (U.endpointPair l).privatePart b=true)
    (p : (scheduleNode S k).physicalParent) :
    Injective (fun n=>(U.privateAdjacentReservoir l b he).raw U S k p n) := by
  intro i j e
  let R := U.privateAdjacentReservoir l b he
  have h := congrArg (fun u=>U.splitPhysicalName S k (l,b,u)) e
  rw [R.raw_identity p i,R.raw_identity p j] at h
  exact (R.role.at_index _ i).symm.trans
    ((congrArg PrintedSplitDatum.index h).trans (R.role.at_index _ j))

end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.singleReservoirSplitRealizes_of_all_requests
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.privateAdjacentReservoir_position

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
namespace PrintedActualChartFiniteState
open CommonMiddleWindow IndependentMatching
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a} {k : Rank a}
    {U : CommonMiddleWindow} {F : Bool→RawReindexing (printedDiagramSpec S)}
    {W : Bool→List (PrintedRawFiniteRead L S)} {A : Finset (PrintedRawPairSource (a:=a))}

theorem actual_privateSplit_provides_scores
    (M : ActualMasterBank U S k) (l : Bool)
    (B : PrintedActualChartFiniteState (U.endpointPair l) S k (M.adjacentDiagram l) F W A)
    (hF : ∀ b r i,(F b).perm r i=i)
    (d : (U.endpointPair l).ExactPairChart S k) (b : Bool) (J : ℕ)
    (he : (U.endpointPair l).privatePart b=true)
    (hZ : ∀ Q∈W b,Q.targetHolds ((U.endpointPair l).exactChartDiagram S k b d))
    (w : (scheduleNode S k).physicalParent)
    (all : ∀ (v : PrintedSplitRole) (p : (scheduleNode S k).physicalParent)
      (G : Finset (ActualTypedSplitRequest U k v)),
      Injective (fun t : G=>t.1.port S)→
      ∀ N,∃ n≥N,∀ t : G,M (t.1.site p n)∈t.1.openTest p n) :
    ∀ N : Finset ℕ, ∃ i∉N,
      (actualPairRankPosition S (U.endpointPair l) k k b ((F b).perm k i)).1=w ∧
      (∃ m,((U.endpointPair l).splitDigitRaw S k b ((F b).perm k i)).1=.inr m) ∧
      PrintedSingleRawPortScores B ((U.endpointPair l).exactChartDiagram S k · d) b k J i := by
  intro N
  let R := U.privateAdjacentReservoir l b he
  let V (i : ℕ) := i∉N ∧
    ((actualPairRankPosition S (U.endpointPair l) k k b i).1=w ∧
      (∃ m,((U.endpointPair l).splitDigitRaw S k b i).1=.inr m))
  have H (Q : OrdinaryVertexPattern k) (K : Option (PrefixPayloadWord k)) :
      ∃ i,V i ∧ U.OrdinaryVertexRealizes S k M l b Q i ∧
        ∀ v : K.toFinset,M.readFields.payload k v.1.1.down (Quot.mk _ (l,b,i))∈printedFiniteWordCylinder v.1.2 := by
    let f := R.raw U S k w
    obtain ⟨n,hN,hV,hP⟩ := trialBeyondFinite (privateAdjacentReservoir_inj l b he w) N
      (fun n=>U.OrdinaryVertexRealizes S k M l b Q (f n) ∧
        ∀ v : K.toFinset,M.readFields.payload k v.1.1.down (Quot.mk _ (l,b,f n))∈printedFiniteWordCylinder v.1.2)
      (fun N'=>singleReservoirSplitRealizes_of_all_requests R
        (R.upperPort_inj_of_private (U.privateAdjacentReservoir_role l b he)) M w Q K N' all)
    exact ⟨f n,⟨hN,privateAdjacentReservoir_position l b he w n⟩,hV,hP⟩
  obtain ⟨i,⟨hN,hP,hK⟩,hi⟩ := printedActualScores_of_ordinary_physical_trial M l b B hF d k J hZ V H
  exact ⟨i,hN,by rw [hF]; exact hP,by rw [hF]; exact hK,hi⟩

end PrintedActualChartFiniteState
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedActualChartFiniteState.actual_privateSplit_provides_scores

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
namespace PrintedActualChartFiniteState
open CommonMiddleWindow IndependentMatching
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a} {k : Rank a}
    {U : CommonMiddleWindow} {F : Bool→RawReindexing (printedDiagramSpec S)}
    {W : Bool→List (PrintedRawFiniteRead L S)} {A : Finset (PrintedRawPairSource (a:=a))}

theorem printedActualScores_of_fresh_ordinary_trial
    (M : ActualMasterBank U S k) (l b : Bool)
    (B : PrintedActualChartFiniteState (U.endpointPair l) S k (M.adjacentDiagram l) F W A)
    (hF : ∀ b r i,(F b).perm r i=i)
    (d : (U.endpointPair l).ExactPairChart S k) (r : Rank a) (J : ℕ)
    (hZ : ∀ Q∈W b,Q.targetHolds ((U.endpointPair l).exactChartDiagram S k b d))
    (w : (scheduleNode S r).physicalParent) (hr : 0<r.1) (f : ℕ→ℕ) (hf : Injective f)
    (hParent : ∀ n,(scheduleNode S r).parentSlot (f n)=w)
    (all : ∀ (Q : OrdinaryVertexPattern r) (N : ℕ),
      ∃ n≥N,U.OrdinaryVertexRealizes S k M l b Q (f n)) :
    ∀ N : Finset ℕ, ∃ i∉N,
      (actualPairRankPosition S (U.endpointPair l) k r b ((F b).perm r i)).1=w ∧
      PrintedSingleRawPortScores B ((U.endpointPair l).exactChartDiagram S k · d) b r J i := by
  intro N
  let V (i : ℕ) := i∉N ∧ (scheduleNode S r).parentSlot i=w
  have H (Q : OrdinaryVertexPattern r) (P : Option (PrefixPayloadWord r)) :
      ∃ i,V i ∧ U.OrdinaryVertexRealizes S k M l b Q i ∧
        ∀ u : P.toFinset,M.readFields.payload r u.1.1.down (Quot.mk _ (l,b,i))∈printedFiniteWordCylinder u.1.2 := by
    obtain ⟨n,hn,h⟩ := trialBeyondFinite hf N _ (all Q)
    exact ⟨f n,⟨hn,hParent n⟩,h,fun v=>(ne_of_gt hr v.1.1.down).elim⟩
  obtain ⟨i,⟨hN,hPar⟩,h⟩ := B.printedActualScores_of_ordinary_physical_trial M l b hF d r J hZ V H
  exact ⟨i,hN,by rw [hF]; exact (NodeChart.pairPosition_parentSlot _ _ _).trans hPar,h⟩

theorem printedActualScores_postWindow
    (M : ActualMasterBank U S k) (l b : Bool)
    (B : PrintedActualChartFiniteState (U.endpointPair l) S k (M.adjacentDiagram l) F W A)
    (hF : ∀ b r i,(F b).perm r i=i)
    (d : (U.endpointPair l).ExactPairChart S k) (r : Rank a) (J : ℕ)
    (hZ : ∀ Q∈W b,Q.targetHolds ((U.endpointPair l).exactChartDiagram S k b d))
    (w : (scheduleNode S r).physicalParent) (hr : k.1+2<r.1)
    (all : ∀ (Q : OrdinaryVertexPattern r) (N : ℕ),
      ∃ n≥N,U.OrdinaryVertexRealizes S k M l b Q (U.ordinaryPhysicalVertexTrial S k hr l b w n)) :
    ∀ N : Finset ℕ, ∃ i∉N,
      (actualPairRankPosition S (U.endpointPair l) k r b ((F b).perm r i)).1=w ∧
      PrintedSingleRawPortScores B ((U.endpointPair l).exactChartDiagram S k · d) b r J i :=
  B.printedActualScores_of_fresh_ordinary_trial M l b hF d r J hZ w ((zero_le : (0:Ordinal)≤_).trans_lt hr)
    (U.ordinaryPhysicalVertexTrial S k hr l b w) (U.ordinaryPhysicalVertexTrial_injective S k hr l b w)
    (U.ordinaryPhysicalVertexTrial_parentSlot S k hr l b w) all

theorem printedActualScores_nextOrdinary
    (M : ActualMasterBank U S k) (l b : Bool)
    (B : PrintedActualChartFiniteState (U.endpointPair l) S k (M.adjacentDiagram l) F W A)
    (hF : ∀ b r i,(F b).perm r i=i)
    (d : (U.endpointPair l).ExactPairChart S k) (r : Rank a) (J : ℕ)
    (hZ : ∀ Q∈W b,Q.targetHolds ((U.endpointPair l).exactChartDiagram S k b d))
    (w : (scheduleNode S r).physicalParent) (hr : r.1=k.1+2) (hl : U.IsOrdinaryNextLeg l b)
    (all : ∀ (Q : OrdinaryVertexPattern r) (N : ℕ),
      ∃ n≥N,U.OrdinaryVertexRealizes S k M l b Q (U.nextOrdinaryVertexTrial S k hr l b hl w n)) :
    ∀ N : Finset ℕ, ∃ i∉N,
      (actualPairRankPosition S (U.endpointPair l) k r b ((F b).perm r i)).1=w ∧
      PrintedSingleRawPortScores B ((U.endpointPair l).exactChartDiagram S k · d) b r J i := by
  have hp : 0<r.1 := (zero_le : (0:Ordinal)≤k.1).trans_lt (by
    rw [hr,←one_add_one_eq_two,←add_assoc]
    exact (lt_add_one k.1).trans (lt_add_one _))
  exact B.printedActualScores_of_fresh_ordinary_trial M l b hF d r J hZ w hp
    (U.nextOrdinaryVertexTrial S k hr l b hl w) (U.nextOrdinaryVertexTrial_injective S k hr l b hl w)
    (U.nextOrdinaryVertexTrial_parentSlot S k hr l b hl w) all

end PrintedActualChartFiniteState
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedActualChartFiniteState.printedActualScores_postWindow
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedActualChartFiniteState.printedActualScores_nextOrdinary

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
namespace PairWindowSpec
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a} {k : Rank a}

theorem nearby_chart_rawBit_agree_of_owners (P : PairWindowSpec) (d : P.ExactPairChart S k)
    (q r : Rank a) (h : q.1+1=r.1) (hr : r.1≤k.1) (b c : Bool) (i j u v : ℕ)
    (eR : P.vertexOwner S k r b i=P.vertexOwner S k r c j)
    (eL : P.vertexOwner S k q b u=P.vertexOwner S k q c v) :
    occurrenceReadRaw P S k (P.exactChartDiagram S k · d) (.bit b q r h i u) =
      occurrenceReadRaw P S k (P.exactChartDiagram S k · d) (.bit c q r h j v) := by
  have e := congrArg (PrintedPairOwner.bit r)
    (congrArg₂ PrintedPairBitOwner.ordinary eR eL)
  have eo : P.occurrenceOwner S k (.bit b q r h i u)=P.occurrenceOwner S k (.bit c q r h j v) := by
    simpa only [occurrenceOwner,printedPairEdgeMode_beforeSplit hr,bitOwner] using e
  exact P.rawPairCompatible_of_chart S k d (.bit b q r h i u) (.bit c q r h j v) eo

theorem prefix_chart_payload_agree (P : PairWindowSpec) (d : P.ExactPairChart S k)
    (r : Rank a) (hr : r.1<k.1) (h : r.1=0) (b c : Bool) (i : ℕ) :
    occurrenceReadRaw P S k (P.exactChartDiagram S k · d) (.base b r h i)=
      occurrenceReadRaw P S k (P.exactChartDiagram S k · d) (.base c r h i) := by
  have H (b : Bool) : P.vertexOwner S k r b i=.prefix i := by simp [vertexOwner,hr]
  exact P.rawPairCompatible_of_chart S k d (.base b r h i) (.base c r h i) (congrArg (PrintedPairOwner.base r) ((H b).trans (H c).symm))

theorem prefix_chart_path_agree (P : PairWindowSpec) (d : P.ExactPairChart S k)
    (r : Rank a) (hr : r.1<k.1) (h : IsSuccLimit r.1) (b c : Bool) (i : ℕ) :
    occurrenceReadRaw P S k (P.exactChartDiagram S k · d) (.path b r h i)=
      occurrenceReadRaw P S k (P.exactChartDiagram S k · d) (.path c r h i) := by
  have H (b : Bool) : P.vertexOwner S k r b i=.prefix i := by simp [vertexOwner,hr]
  exact P.rawPairCompatible_of_chart S k d (.path b r h i) (.path c r h i) (congrArg (PrintedPairOwner.path r) ((H b).trans (H c).symm))

end PairWindowSpec

namespace PrintedActualChartFiniteState
open CommonMiddleWindow IndependentMatching
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a} {k : Rank a}
    {P : PairWindowSpec} {x : Bool→Diagram (printedDiagramSpec S)}
    {F : Bool→RawReindexing (printedDiagramSpec S)}
    {W : Bool→List (PrintedRawFiniteRead L S)} {A : Finset (PrintedRawPairSource (a:=a))}

theorem picked_vertexOwner_iff
    (B : PrintedActualChartFiniteState P S k x F W A)
    (hF : ∀ b r i,(F b).perm r i=i)
    (b c : Bool) (r : Rank a) (i j : ℕ)
    (hi : (⟨b,r,i⟩ : PrintedRawPairSource)∈A) (hj : (⟨c,r,j⟩ : PrintedRawPairSource)∈A) :
    P.vertexOwner S k r b (B.pick b r i)=P.vertexOwner S k r c (B.pick c r j) ↔
      P.vertexOwner S k r b i=P.vertexOwner S k r c j := by
  have E := B.packet.vertexKey_iff P S k r b c (B.pick b r i) (B.pick c r j)
  rw [B.picked_perm_eq hF b r i hi,B.picked_perm_eq hF c r j hj] at E
  exact E.symm

theorem actualSingleReferencePath_agrees_in_prefix
    (B : PrintedActualChartFiniteState P S k x F W A)
    (d : P.ExactPairChart S k) (r : Rank a) (hr : r.1<k.1) (J : ℕ)
    (hl : IsSuccLimit r.1) (b c : Bool) :
    B.actualSingleReferencePath d b r J hl=B.actualSingleReferencePath d c r J hl := by
  let ref (b : Bool) := B.actualSingleReferencePath d b r J hl
  let q n := (scheduleLadder L r hl n).1
  let z := (P.exactChartDiagram S k · d)
  have H (n : ℕ) (b : Bool) : prefixRead n (S.words r n) (ref b)=
      ((B.packet.installedReindex P S k b).perm (q n)).symm (prefixRead n (S.words r n)
        (occurrenceReadRaw P S k z (.path b r hl J))) :=
    (B.packet.installedReindex P S k b).inverse.path r hl (scheduleLadder L r hl) (S.words r)
      (scheduleShape_limit S r hl) _ n
  have E (n : ℕ) : ((B.packet.installedReindex P S k b).perm (q n))=
      ((B.packet.installedReindex P S k c).perm (q n)) := by
    have hh := B.packet.installedReindex_prefix P S k (q n) ((scheduleLadder L r hl n).2.trans hr)
    cases b <;> cases c
    · rfl
    · exact hh
    · exact hh.symm
    · rfl
  have T (n : ℕ) : prefixRead n (S.words r n) (ref b)=prefixRead n (S.words r n) (ref c) := by
    rw [H n b,H n c,E n,P.prefix_chart_path_agree d r hr hl b c J]
  funext n
  exact congrFun ((S.words r n).injective (T n)) ⟨n,Nat.lt_succ_self n⟩

end PrintedActualChartFiniteState
end
end InvariantsUniversality.Chapter4.Interval

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
namespace PrintedActualChartFiniteState
open CommonMiddleWindow IndependentMatching
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a} {k : Rank a}
    {U : CommonMiddleWindow} {F : Bool→RawReindexing (printedDiagramSpec S)}
    {W : Bool→List (PrintedRawFiniteRead L S)} {A : Finset (PrintedRawPairSource (a:=a))}

theorem actual_sharedPrefix_provides_scores
    (M : ActualMasterBank U S k) (l : Bool)
    (B : PrintedActualChartFiniteState (U.endpointPair l) S k (M.adjacentDiagram l) F W A)
    (hF : ∀ b r i,(F b).perm r i=i)
    (d : (U.endpointPair l).ExactPairChart S k) (r : Rank a) (J : ℕ) (hr : r.1<k.1)
    (hZ : ∀ b Q,Q∈W b→Q.targetHolds ((U.endpointPair l).exactChartDiagram S k b d))
    (w : (scheduleNode S r).physicalParent)
    (all : ∀ (Q : U.PrefixVertexPattern S k r) (N : ℕ),
      ∃ n≥N,U.PrefixVertexRealizes S k hr M l false Q (U.prefixPhysicalVertexTrial S k hr l false w n)) :
    ∀ N : Finset ℕ, ∃ i : Bool→ℕ, i false∉N ∧
      (actualPairRankPosition S (U.endpointPair l) k r false ((F false).perm r (i false))).1=w ∧
      ((F true).perm r (i true)=(F false).perm r (i false)) ∧
      ∀ b,PrintedSingleRawPortScores B ((U.endpointPair l).exactChartDiagram S k · d) b r J (i b) := by
  let P := U.endpointPair l
  let z := (P.exactChartDiagram S k · d)
  let depth := ((W false++W true).map PrintedRawFiniteRead.readSpan).foldr max 0
  have hbnd (b : Bool) (Q : PrintedRawFiniteRead L S) (hQ : Q∈W b) : Q.readSpan≤depth :=
    List.map_entry_le_foldMax _ _ _ (by
      cases b
      · exact List.mem_append_left _ hQ
      · exact List.mem_append_right _ hQ)
  let BW : Option (PrefixPayloadWord r) :=
    if h : r.1=0 then some (⟨h⟩,completeTableauWord depth (occurrenceReadRaw P S k z (.base false r h J))) else none
  let PW : Option (OrdinaryPathWord r) :=
    if h : IsSuccLimit r.1 then some (⟨h⟩,completeTableauWord depth (B.actualSingleReferencePath d false r J h)) else none
  let IL := {i : A // i.1.rank.1+1=r.1}
  let IU := {i : A // r.1+1=i.1.rank.1}
  let : Fintype IL := Fintype.ofFinite _
  let : Fintype IU := Fintype.ofFinite _
  let lo (i : IL) : OrdinaryIncoming r×ℕ :=
    (⟨i.1.1.rank,i.2⟩,B.pick i.1.1.side i.1.1.rank i.1.1.index)
  let lv (i : IL) : Bool :=
    occurrenceReadRaw P S k z (.bit i.1.1.side i.1.1.rank r i.2 J i.1.1.index)
  let up (i : IU) : U.PrefixOutgoingPort S k r :=
    ⟨⟨i.1.1.rank,i.2⟩,Quot.mk _ (l,i.1.1.side,B.pick i.1.1.side i.1.1.rank i.1.1.index)⟩
  let uv (i : IU) : Bool :=
    occurrenceReadRaw P S k z (.bit i.1.1.side r i.1.1.rank i.2 i.1.1.index J)
  have hOwn (b c : Bool) (i : ℕ) : P.vertexOwner S k r b i=P.vertexOwner S k r c i := by
    simp [PairWindowSpec.vertexOwner,hr]
  have hLay (d : P.ExactPairChart S k) (q : Rank a) (hq : q.1+1=r.1) (b c : Bool) (i j : ℕ) :
      occurrenceReadRaw P S k (P.exactChartDiagram S k · d) (.bit b q r hq i j)=
      occurrenceReadRaw P S k (P.exactChartDiagram S k · d) (.bit c q r hq i j) := by
    have e : q.1<k.1 := ((lt_add_one _).trans_eq hq).trans hr
    exact P.nearby_chart_rawBit_agree_of_owners d q r hq hr.le b c i i j j (hOwn b c i)
      (by simp [PairWindowSpec.vertexOwner,e])
  have hl (i j : IL) (e : lo i=lo j) : lv i=lv j := by
    rcases i with ⟨⟨⟨b,qi,i⟩,hi⟩,hqi⟩
    rcases j with ⟨⟨⟨c,qj,j⟩,hj⟩,hqj⟩
    have er : qi=qj := occurrencePredUnique hqi hqj
    subst qj
    have e' := B.equal_picked_prefix_indices hF b c qi (((lt_add_one _).trans_eq hqi).trans hr) i j hi hj
      (congrArg Prod.snd e)
    subst j
    exact hLay d qi hqi b c J i
  have hu (i j : IU) (e : up i=up j) : uv i=uv j := by
    rcases i with ⟨⟨⟨b,qi,i⟩,hi⟩,hqi⟩
    rcases j with ⟨⟨⟨c,qj,j⟩,hj⟩,hqj⟩
    have er : qi=qj := Subtype.ext (hqi.symm.trans hqj)
    subst qj
    have e' : Quot.mk (U.vertexSiteStep S k qi) (l,b,B.pick b qi i)=
      Quot.mk _ (l,c,B.pick c qi j) := eq_of_heq (Sigma.mk.inj_iff.mp e).2
    have E := U.vertexQuotient_reflectsLocalOwners S k qi l b c _ _ e'
    have E' := (B.picked_vertexOwner_iff hF b c qi i j hi hj).mp E
    exact P.nearby_chart_rawBit_agree_of_owners d r qi hqi (hqi ▸ add_one_le_iff.2 hr) b c i j J J E' (hOwn b c J)
  obtain ⟨LL,VL,hLL⟩ := descendFiniteProbes (Finset.univ : Finset IL).toList lo lv
    (fun i _ j _ e=>hl i j e)
  obtain ⟨UU,VU,hUU⟩ := descendFiniteProbes (Finset.univ : Finset IU).toList up uv
    (fun i _ j _ e=>hu i j e)
  let Q : U.PrefixVertexPattern S k r := ⟨LL,VL,UU,VU,PW,BW⟩
  intro N
  obtain ⟨i,hi,hPar,hL,hU,hP,hB⟩ := U.prefix_vertex_trial_actual_chart_avoiding S k hr M l false w Q N (all Q)
  let d₀ := actualAmalgamAdjacent M.readFields.actualAmalgam l
  refine ⟨(fun _=>i),hi,(by rw [hF]; exact (NodeChart.pairPosition_parentSlot _ _ _).trans hPar),
    (by rw [hF,hF]),fun b=>⟨?_,?_,?_,?_⟩⟩
  · intro h0 src j v hW
    let w₀ := completeTableauWord depth (occurrenceReadRaw P S k z (.base false r h0 J))
    have hw : ((⟨h0⟩,w₀) : PrefixPayloadWord r)∈BW.toFinset := by simp [BW,dite_eq_left h0,w₀]
    have hd : j<depth := hbnd b (.base r h0 src J j v) hW
    have E : occurrenceReadRaw P S k (M.adjacentDiagram l) (.base false r h0 i)∈printedFiniteWordCylinder w₀ := by
      exact (P.rawReadout_on_chart S k d₀ (.base false r h0 i)).symm ▸ hB ⟨(⟨h0⟩,w₀),hw⟩
    calc
      occurrenceReadRaw P S k (M.adjacentDiagram l) (.base b r h0 i) j =
        occurrenceReadRaw P S k (M.adjacentDiagram l) (.base false r h0 i) j :=
          congrFun (P.prefix_chart_payload_agree d₀ r hr h0 b false i) j
      _ = occurrenceReadRaw P S k z (.base false r h0 J) j := completeTableauWord_reads depth _ _ E j hd
      _ = occurrenceReadRaw P S k z (.base b r h0 J) j := congrFun (P.prefix_chart_payload_agree d r hr h0 false b J) j
      _ = v := hZ b _ hW
  · intro hlim src n u m hW hm
    let w₀ := completeTableauWord depth (B.actualSingleReferencePath d false r J hlim)
    have hw : ((⟨hlim⟩,w₀) : OrdinaryPathWord r)∈PW.toFinset := by simp [PW,dite_eq_left hlim,w₀]
    have hd : n+1≤depth := hbnd b (.path r hlim src J n u m) hW
    have E : occurrenceReadRaw P S k (M.adjacentDiagram l) (.path b r hlim i)∈printedFiniteWordCylinder w₀ := by
      exact ((P.prefix_chart_path_agree d₀ r hr hlim b false i).trans
        (P.rawReadout_on_chart S k d₀ (.path false r hlim i))).symm ▸ hP ⟨(⟨hlim⟩,w₀),hw⟩
    have H : ∀ j : Fin (n+1),
        occurrenceReadRaw P S k (M.adjacentDiagram l) (.path b r hlim i) j=
          B.actualSingleReferencePath d b r J hlim j := by
      intro j
      exact (completeTableauWord_reads depth _ _ E j (j.2.trans_le hd)).trans
        (congrFun (B.actualSingleReferencePath_agrees_in_prefix d r hr J hlim false b) j)
    exact (congrArg (S.words r n) (funext H)).trans
      (B.actualSingleReferencePath_matches hF d b r J hlim n m hm (hZ b _ hW))
  · intro q h p hp
    obtain ⟨j,hj,he⟩ := List.mem_map.mp hp
    let z' : IL := ⟨⟨⟨b,q,j⟩,(mem_oldIndices b q j).mp (Finset.mem_toList.mp hj)⟩,h⟩
    obtain ⟨hz,e⟩ := hLL z' (Finset.mem_toList.mpr (Finset.mem_univ _))
    rw [←he]
    exact (hLay d₀ q h b false i (B.pick b q j)).trans
      ((P.rawReadout_on_chart S k d₀ (.bit false q r h i (B.pick b q j))).trans ((hL ⟨lo z',hz⟩).trans e))
  · intro q h p hp
    obtain ⟨j,hj,he⟩ := List.mem_map.mp hp
    let z' : IU := ⟨⟨⟨b,q,j⟩,(mem_oldIndices b q j).mp (Finset.mem_toList.mp hj)⟩,h⟩
    obtain ⟨hz,e⟩ := hUU z' (Finset.mem_toList.mpr (Finset.mem_univ _))
    rw [←he]
    exact (P.rawReadout_on_chart S k d₀ (.bit b r q h (B.pick b q j) i)).trans
      ((hU ⟨up z',hz⟩ l b (B.pick b q j) rfl).trans e)

end PrintedActualChartFiniteState
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedActualChartFiniteState.actual_sharedPrefix_provides_scores

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option linter.style.haveILetI false
namespace CommonMiddleWindow
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {U : CommonMiddleWindow}
    {S : PrintedSchedule L a} {k : Rank a}

inductive MiddleExistingTrialPort (S : PrintedSchedule L a) (k : Rank a)
  | lower (d : (scheduleNode S k).physicalParent) (j : ℕ) (opposite : Bool)
  | upper (r : Rank a) (hr : r.1=k.1+2) (i : ℕ)

instance middleExistingTrialPort_countable [Countable (Rank a)] :
    Countable (MiddleExistingTrialPort S k) := by
  letI := (scheduleNode S k).physicalParentCode.injective.countable
  let f : MiddleExistingTrialPort S k →
      (((scheduleNode S k).physicalParent×ℕ×Bool) ⊕ ({r : Rank a // r.1=k.1+2}×ℕ))
    | .lower d i b=>.inl (d,i,b)
    | .upper r hr i=>.inr (⟨r,hr⟩,i)
  apply Function.Injective.countable (f:=f)
  intro x y e
  cases x <;> cases y <;> simp_all [f]

def MiddleExistingTrialPort.profile : MiddleExistingTrialPort S k→ActualMiddleFreePort S k
  | .lower d j true=>.inl (d,j)
  | .lower d j false=>.inr (.inl (d,j))
  | .upper _ _ i=>.inr (.inr i)

theorem MiddleExistingTrialPort.profile_injective :
    Injective (MiddleExistingTrialPort.profile : MiddleExistingTrialPort S k→ActualMiddleFreePort S k) := by
  intro x y e
  cases x with
  | lower d j b =>
    cases y with
    | lower d' j' b'=>
      cases b <;> cases b' <;> simp_all [MiddleExistingTrialPort.profile]
    | upper r hr i => cases b <;> simp_all [MiddleExistingTrialPort.profile]
  | upper r hr i =>
    cases y with
    | lower d j b =>cases b <;> simp_all [MiddleExistingTrialPort.profile]
    | upper r' hr' i' =>
      have he : r=r' := Subtype.ext (hr.trans hr'.symm)
      subst r'
      simp_all [MiddleExistingTrialPort.profile]

def middleExistingRaw (q : Rank a) (hq : q.1=k.1+1) (l : Bool)
    (p : (scheduleNode S q).physicalParent) (c : U.IncidentClass l) (j n : ℕ) : ℕ :=
  (U.middleSuccessorPosition S k q hq l).symm (p,U.trialMember l c j n)

theorem middleExistingRaw_fresh (q : Rank a) (hq : q.1=k.1+1) (l : Bool)
    (p : (scheduleNode S q).physicalParent) (c : U.IncidentClass l) (j : ℕ) :
    Injective (middleExistingRaw (S:=S) (k:=k) q hq l p c j) := by
  intro x y h
  have e := (U.middleSuccessorPosition S k q hq l).symm.injective h
  exact U.trialMember_injective l c j (congrArg Prod.snd e)

def MiddleExistingTrialPort.site (q : Rank a) (hq : q.1=k.1+1) (l : Bool)
    (p : (scheduleNode S q).physicalParent) (c : U.IncidentClass l) (j n : ℕ) :
    MiddleExistingTrialPort S k→ActualMasterSite U S k
  | .lower d w true=>.bit k q hq.symm (Quot.mk _ (l,!l,middleExistingRaw q hq l p c j n,
      (U.middleSplitPosition S k l).symm (d,middlePhysicalColumn.symm (.inl (!l,w)))))
  | .lower d w false=>.bit k q hq.symm (Quot.mk _ (l,!l,middleExistingRaw q hq l p c j n,
      (U.middleSplitPosition S k l).symm (d,.inr (.inr w))))
  | .upper r hr t=>.bit q r (windowSecond_edge k q r hq hr) (Quot.mk _
      (l,!l,(if l then (U.switchWholeTower S k).perm r t else t),middleExistingRaw q hq l p c j n))

theorem MiddleExistingTrialPort.site_fibre (q : Rank a) (hq : q.1=k.1+1) (l : Bool)
    (p : (scheduleNode S q).physicalParent) (c : U.IncidentClass l) (j n : ℕ)
    (t : MiddleExistingTrialPort S k) : (t.site q hq l p c j n).Fibre=Bool := by
  cases t with
  | lower d w b=>cases b <;> rfl
  | upper _ _ _=>rfl

def MiddleExistingTrialPort.read (q : Rank a) (hq : q.1=k.1+1) (l : Bool)
    (p : (scheduleNode S q).physicalParent) (c : U.IncidentClass l) (j n : ℕ)
    (t : MiddleExistingTrialPort S k) (A : ActualMasterBank U S k) : Bool :=
  Eq.mp (t.site_fibre q hq l p c j n) (A (t.site q hq l p c j n))

theorem MiddleExistingTrialPort.label (gap : PrintedWidthTwo (L:=L) a)
    (q : Rank a) (hq : q.1=k.1+1) (l : Bool)
    (p : (scheduleNode S q).physicalParent) (c : U.IncidentClass l) (j n : ℕ)
    (t : MiddleExistingTrialPort S k) : (t.site q hq l p c j n).windowLabel gap=
      some (printedMiddleMemberPort l true ((scheduleNode S q).physicalParentCode p)
        (U.incidentCode l c) j n (actualMiddleFreePortCode S k t.profile)) := by
  let B : U.GlobalBits S k := fun _ _ _ _=>false
  cases t with
  | lower d w opposite=>
    cases opposite
    · unfold MiddleExistingTrialPort.site
      rw [ActualMasterSite.windowLabel_first gap q hq]
      apply congrArg some
      apply bitTag_eq_of_allBoolTests
      intro A
      have e := middleMemberTrial_first_bit B gap A q hq l p c j n d w false
      dsimp only at e
      rwa [B.useWindow_first gap A q hq] at e
    · unfold MiddleExistingTrialPort.site
      rw [ActualMasterSite.windowLabel_first gap q hq]
      apply congrArg some
      apply bitTag_eq_of_allBoolTests
      intro A
      have e := middleMemberTrial_first_bit B gap A q hq l p c j n d w true
      dsimp only at e
      rwa [B.useWindow_first gap A q hq] at e
  | upper r hr i=>
    unfold MiddleExistingTrialPort.site
    let h := windowSecond_edge k q r hq hr
    rw [ActualMasterSite.windowLabel_next gap q r h hq hr]
    apply congrArg some
    apply bitTag_eq_of_allBoolTests
    intro A
    have e := middleMemberTrial_next_bit B gap A q r h hq hr l p c j n i
    dsimp only at e
    rwa [B.useWindow_next gap A q r h hq hr] at e

theorem one_middle_existingMember_actual_patterns (gap : PrintedWidthTwo (L:=L) a)
    (q : Rank a) (hq : q.1=k.1+1) (l : Bool)
    (p : (scheduleNode S q).physicalParent) (c : U.IncidentClass l) (j : ℕ)
    (F : Finset (MiddleExistingTrialPort S k)) (bits : F→Bool) :
    {A : ActualMasterBank U S k | ∀ N,∃ n≥N,∀ t : F,t.1.read q hq l p c j n A=bits t}∈residual _ := by
  let site (n : ℕ) (t : F) := t.1.site q hq l p c j n
  let name (n : ℕ) (t : F) :=
    printedMiddleMemberPort l true ((scheduleNode S q).physicalParentCode p) (U.incidentCode l c) j n
      (actualMiddleFreePortCode S k t.1.profile)
  let V (n : ℕ) (t : F) : Set ((site n t).Fibre) := {x | Eq.mp (t.1.site_fibre q hq l p c j n) x=bits t}
  suffices h : {A : ActualMasterBank U S k | ∀ N,∃ n≥N,∀ t : F,A (site n t)∈V n t}∈residual _ from h
  apply residual_actualMaster_windowPatterns gap site name
    (fun n=> (printedMiddleMemberPort_injective l true ((scheduleNode S q).physicalParentCode p)
      (U.incidentCode l c) j n).comp ((actualMiddleFreePortCode_injective S k).comp
        (MiddleExistingTrialPort.profile_injective.comp Subtype.val_injective)))
    (fun n t=>t.1.label gap q hq l p c j n)
    (printedMiddleMemberTrialNumber l)
    (fun n t=>printedMiddleMemberPort_trialNumber l true ((scheduleNode S q).physicalParentCode p)
      (U.incidentCode l c) j n (actualMiddleFreePortCode S k t.1.profile)) V
  · intro n t
    rcases t with ⟨t,ht⟩
    cases t with
    | lower d w b=>cases b <;> change IsOpen ({x : Bool | _} : Set Bool) <;> exact isOpen_discrete _
    | upper r hr i=>change IsOpen ({x : Bool | _} : Set Bool); exact isOpen_discrete _
  · intro n t
    exact ⟨Eq.mp (t.1.site_fibre q hq l p c j n).symm (bits t),by simp [V,site]⟩

inductive EndpointExistingTrialPort (S : PrintedSchedule L a) (k : Rank a)
  | lower (d : (scheduleNode S k).physicalParent) (j : ℕ)
  | upper (r : Rank a) (hr : r.1=k.1+2) (i : ℕ)

instance endpointExistingTrialPort_countable [Countable (Rank a)] :
    Countable (EndpointExistingTrialPort S k) := by
  letI := (scheduleNode S k).physicalParentCode.injective.countable
  let f : EndpointExistingTrialPort S k →
      (((scheduleNode S k).physicalParent×ℕ) ⊕ ({r : Rank a // r.1=k.1+2}×ℕ))
    | .lower d i=>.inl (d,i)
    | .upper r hr i=>.inr (⟨r,hr⟩,i)
  apply Function.Injective.countable (f:=f)
  intro x y e
  cases x <;> cases y <;> simp_all [f]

def endpointExistingRaw (q : Rank a) (hq : q.1=k.1+1) (l : Bool)
    (he : (U.endpointPair l).privatePart l=true)
    (p : (scheduleNode S q).physicalParent) (c : U.EndpointClass l) (n : ℕ) : ℕ :=
  (U.endpointSuccessorPosition S k q hq l).symm (p,U.endpointMemberInClass l he c n)

theorem endpointExistingRaw_fresh (q : Rank a) (hq : q.1=k.1+1) (l : Bool)
    (he : (U.endpointPair l).privatePart l=true)
    (p : (scheduleNode S q).physicalParent) (c : U.EndpointClass l) :
    Injective (endpointExistingRaw (S:=S) (k:=k) q hq l he p c) := by
  intro x y h
  have e := congrArg (U.endpointSuccessorPosition S k q hq l) h
  simp only [endpointExistingRaw,Equiv.apply_symm_apply] at e
  have ee := congrArg (fun z=>U.endpointBitRow l ((scheduleNode S q).physicalParentCode p) z.2) e
  simpa only [U.endpointMemberInClass_row,Prod.mk.injEq,true_and] using ee

def EndpointExistingTrialPort.site (q : Rank a) (hq : q.1=k.1+1) (l : Bool)
    (he : (U.endpointPair l).privatePart l=true)
    (p : (scheduleNode S q).physicalParent) (c : U.EndpointClass l) (n : ℕ) :
    EndpointExistingTrialPort S k→ActualMasterSite U S k
  | .lower d w=>.bit k q hq.symm (Quot.mk _ (l,l,endpointExistingRaw q hq l he p c n,
      U.rawEndpointPrivateSplit S k l he d w))
  | .upper r hr i=>.bit q r (windowSecond_edge k q r hq hr) (Quot.mk _
      (l,l,i,endpointExistingRaw q hq l he p c n))

theorem EndpointExistingTrialPort.site_fibre (q : Rank a) (hq : q.1=k.1+1) (l : Bool)
    (he : (U.endpointPair l).privatePart l=true)
    (p : (scheduleNode S q).physicalParent) (c : U.EndpointClass l) (n : ℕ)
    (t : EndpointExistingTrialPort S k) : (t.site q hq l he p c n).Fibre=Bool := by cases t <;> rfl

def EndpointExistingTrialPort.read (q : Rank a) (hq : q.1=k.1+1) (l : Bool)
    (he : (U.endpointPair l).privatePart l=true)
    (p : (scheduleNode S q).physicalParent) (c : U.EndpointClass l) (n : ℕ)
    (t : EndpointExistingTrialPort S k) (A : ActualMasterBank U S k) : Bool :=
  Eq.mp (t.site_fibre q hq l he p c n) (A (t.site q hq l he p c n))

def EndpointExistingTrialPort.name (l : Bool) (c : PrintedJunctionEndClass) (n : ℕ) :
    EndpointExistingTrialPort S k→PrintedThreeTowerBit
  | .lower d w=>.endpointPrivate l (c,n) (Nat.pair ((scheduleNode S k).physicalParentCode d) w)
  | .upper _ _ t=>.endpointAbove l (c,n) t

theorem EndpointExistingTrialPort.name_injective (l : Bool) (c : PrintedJunctionEndClass) (n : ℕ) :
    Injective (EndpointExistingTrialPort.name (S:=S) (k:=k) l c n) := by
  intro x y e
  cases x <;> cases y <;> simp_all [EndpointExistingTrialPort.name,
    (scheduleNode S k).physicalParentCode.injective.eq_iff]
  rename_i r h i r' h' i'
  have e' : r=r' := Subtype.ext (h.trans h'.symm)
  subst r' i'
  all_goals rfl

def endpointExistingTrialNumber : PrintedThreeTowerBit→ℕ
  | .endpointPrivate _ p _ | .endpointAbove _ p _=>p.2
  | _=>0

theorem EndpointExistingTrialPort.name_number (l : Bool) (c : PrintedJunctionEndClass) (n : ℕ)
    (t : EndpointExistingTrialPort S k) : endpointExistingTrialNumber (t.name l c n)=n := by cases t <;> rfl

theorem EndpointExistingTrialPort.label (gap : PrintedWidthTwo (L:=L) a)
    (q : Rank a) (hq : q.1=k.1+1) (l : Bool)
    (he : (U.endpointPair l).privatePart l=true)
    (p : (scheduleNode S q).physicalParent) (c : U.EndpointClass l) (n : ℕ)
    (t : EndpointExistingTrialPort S k) : (t.site q hq l he p c n).windowLabel gap=
      some (t.name l ((scheduleNode S q).physicalParentCode p,(middleIncidentCode c).1,(middleIncidentCode c).2) n) := by
  let B : U.GlobalBits S k := fun _ _ _ _=>false
  cases t with
  | lower d w=>
    unfold EndpointExistingTrialPort.site
    rw [ActualMasterSite.windowLabel_first gap q hq]
    apply congrArg some
    apply bitTag_eq_of_allBoolTests
    intro A
    have e := endpointMemberTrial_first_bit B gap A q hq l he p c n d w
    dsimp only at e
    rwa [B.useWindow_first gap A q hq] at e
  | upper r hr i=>
    unfold EndpointExistingTrialPort.site
    let h := windowSecond_edge k q r hq hr
    rw [ActualMasterSite.windowLabel_next gap q r h hq hr]
    apply congrArg some
    apply bitTag_eq_of_allBoolTests
    intro A
    have e := endpointMemberTrial_next_bit B gap A q r h hq hr l he p c n i
    dsimp only at e
    rwa [B.useWindow_next gap A q r h hq hr] at e

theorem one_endpoint_existingMember_actual_patterns (gap : PrintedWidthTwo (L:=L) a)
    (q : Rank a) (hq : q.1=k.1+1) (l : Bool) (he : (U.endpointPair l).privatePart l=true)
    (p : (scheduleNode S q).physicalParent) (c : U.EndpointClass l)
    (F : Finset (EndpointExistingTrialPort S k)) (bits : F→Bool) :
    {A : ActualMasterBank U S k | ∀ N,∃ n≥N,∀ t : F,t.1.read q hq l he p c n A=bits t}∈residual _ := by
  let site (n : ℕ) (t : F) := t.1.site q hq l he p c n
  let c' : PrintedJunctionEndClass := ((scheduleNode S q).physicalParentCode p,(middleIncidentCode c).1,(middleIncidentCode c).2)
  let V (n : ℕ) (t : F) : Set ((site n t).Fibre) := {x | Eq.mp (t.1.site_fibre q hq l he p c n) x=bits t}
  suffices h : {A : ActualMasterBank U S k | ∀ N,∃ n≥N,∀ t : F,A (site n t)∈V n t}∈residual _ from h
  apply residual_actualMaster_windowPatterns gap site (fun n (t : F)=>t.1.name l c' n)
    (fun n=> (EndpointExistingTrialPort.name_injective l c' n).comp Subtype.val_injective)
    (fun n t=>t.1.label gap q hq l he p c n)
    endpointExistingTrialNumber (fun n t=>t.1.name_number l c' n) V
  · intro n t
    rcases t with ⟨t,ht⟩
    cases t <;> change IsOpen ({x : Bool | _} : Set Bool) <;> exact isOpen_discrete _
  · intro n t
    exact ⟨Eq.mp (t.1.site_fibre q hq l he p c n).symm (bits t),by simp [V,site]⟩

theorem all_first_existingMember_actual_patterns [Countable (Rank a)] (gap : PrintedWidthTwo (L:=L) a) :
    {A : ActualMasterBank U S k | ∀ (q : Rank a) (hq : q.1=k.1+1) (l : Bool)
      (p : (scheduleNode S q).physicalParent),
      (∀ (c : U.IncidentClass l) (j : ℕ) (F : Finset (MiddleExistingTrialPort S k)) (bits : F→Bool),
        ∀ N,∃ n≥N,∀ t : F,t.1.read q hq l p c j n A=bits t) ∧
      (∀ (he : (U.endpointPair l).privatePart l=true)
        (c : U.EndpointClass l) (F : Finset (EndpointExistingTrialPort S k)) (bits : F→Bool),
        ∀ N,∃ n≥N,∀ t : F,t.1.read q hq l he p c n A=bits t)}∈residual _ := by
  apply eventually_countable_forall.mpr
  intro q
  apply eventually_countable_forall.mpr
  intro hq
  apply eventually_countable_forall.mpr
  intro l
  letI : Countable (scheduleNode S q).physicalParent := (scheduleNode S q).physicalParentCode.injective.countable
  letI : Countable SplitClassKind := printedClassKind_countable
  apply eventually_countable_forall.mpr
  intro p
  refine inter_mem ?_ ?_
  · apply eventually_countable_forall.mpr
    intro c
    apply eventually_countable_forall.mpr
    intro j
    apply eventually_countable_forall.mpr
    intro F
    exact eventually_countable_forall.mpr (one_middle_existingMember_actual_patterns gap q hq l p c j F)
  · apply eventually_countable_forall.mpr
    intro he
    apply eventually_countable_forall.mpr
    intro c
    apply eventually_countable_forall.mpr
    intro F
    exact eventually_countable_forall.mpr (one_endpoint_existingMember_actual_patterns gap q hq l he p c F)

end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.all_first_existingMember_actual_patterns

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
namespace CommonMiddleWindow
open IndependentMatching
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a} {k : Rank a}
    {U : CommonMiddleWindow}

/-- One residual set fixes all finite physical trials of the three views.
Its clauses contain no cylinder test or postulated matcher. -/
structure ActualMasterTrialBanks (A : ActualMasterBank U S k) : Prop where
  beforeSplit : ∀ (r : Rank a) (hk : r.1<k.1) (l b : Bool)
      (p : (scheduleNode S r).physicalParent) (F : U.PrefixVertexPattern S k r) (N : ℕ),
      ∃ n≥N, U.PrefixVertexRealizes S k hk A l b F
        (U.prefixPhysicalVertexTrial S k hk l b p n)
  split : ∀ (v : PrintedSplitRole)
      (p : (scheduleNode S k).physicalParent) (F : Finset (ActualTypedSplitRequest U k v)),
      Injective (fun t : F=>t.1.port S)→∀ N,∃ n≥N,∀ t : F,A (t.1.site p n)∈t.1.openTest p n
  newEndpoint : ∀ (l : Bool) (q : Rank a) (hq : q.1=k.1+1)
      (p : (scheduleNode S q).physicalParent) (κ : ActiveClassKind (U.endpointPair l).occurs l)
      (F : Finset (EndpointNewClassTrialPort U S k l)),
      Injective (fun t : F=>t.1.name q p κ 0)→∀ bits : F→Bool,
      ∀ N,∃ n≥N,∀ t : F,t.1.read q hq p κ n A=bits t
  newMiddle : ∀ (q : Rank a) (hq : q.1=k.1+1) (l : Bool)
      (p : (scheduleNode S q).physicalParent) (κ : ActiveClassKind (U.endpointPair l).occurs (!l))
      (F : Finset ((scheduleNode S k).physicalParent×ℕ)) (bits : F→Bool),
      ∀ N,∃ n≥N,∀ z : F,A (middleNewClassLowerSite q hq l p κ n z.1)=bits z
  newExtra : ∀ (q r : Rank a) (h : q.1+1=r.1)
      (hq : q.1=k.1+1) (hr : r.1=k.1+2) (l : Bool) (he : (U.endpointPair l).extra l=true)
      (p : (scheduleNode S r).physicalParent) (F : Finset ((scheduleNode S q).physicalParent×ℕ))
      (bits : F→Bool), ∀ N,∃ n≥N,∀ z : F,
      A (extraClassLowerMasterSite q r h hq hr l he p n z.1)=bits z
  firstMember : ∀ (q : Rank a) (hq : q.1=k.1+1) (l : Bool)
      (p : (scheduleNode S q).physicalParent),
      (∀ (c : U.IncidentClass l) (j : ℕ) (F : Finset (MiddleExistingTrialPort S k)) (bits : F→Bool),
        ∀ N,∃ n≥N,∀ t : F,t.1.read q hq l p c j n A=bits t) ∧
      (∀ (he : (U.endpointPair l).privatePart l=true)
        (c : U.EndpointClass l) (F : Finset (EndpointExistingTrialPort S k)) (bits : F→Bool),
        ∀ N,∃ n≥N,∀ t : F,t.1.read q hq l he p c n A=bits t)
  extraMember : ∀ (q r : Rank a) (hq : q.1=k.1+1) (hr : r.1=k.1+2)
      (l : Bool) (he : (U.endpointPair l).extra l=true) (p : (scheduleNode S r).physicalParent)
      (F : Finset (ExtraVertexTrialPort U S q r l)) (bits : F→Bool),
      ((∀ z : F,z.1.privateEnough)→∀ c N,∃ n≥N,∀ z : F,z.1.read hq hr he p c n A=bits z) ∧
      (Injective (fun z : F=>z.1.name p 0 0)→∀ N,∃ n≥N,∀ z : F,z.1.read hq hr he p n 0 A=bits z)
  nextOrdinary : ∀ (r : Rank a) (hr : r.1=k.1+2) (l b : Bool) (Hleg : U.IsOrdinaryNextLeg l b)
      (p : (scheduleNode S r).physicalParent) (F : OrdinaryVertexPattern r) (N : ℕ),
      ∃ n≥N, U.OrdinaryVertexRealizes S k A l b F
        (U.nextOrdinaryVertexTrial S k hr l b Hleg p n)
  rest : ∀ (r : Rank a) (hk : k.1+2<r.1) (l b : Bool)
      (p : (scheduleNode S r).physicalParent) (F : OrdinaryVertexPattern r) (N : ℕ),
      ∃ n≥N, U.OrdinaryVertexRealizes S k A l b F
        (U.ordinaryPhysicalVertexTrial S k hk l b p n)
  independent : OrdinaryTrials S k (actualIndependent A)

theorem actualMasterTrialBanks_residual [Countable (Rank a)] (gap : PrintedWidthTwo (L:=L) a) :
    {A : ActualMasterBank U S k | ActualMasterTrialBanks A}∈residual _ := by
  filter_upwards [all_prefix_actual_vertex_trials_residual (U:=U) (S:=S) (k:=k) gap,
    all_actualMaster_split_requests (U:=U) (S:=S) (k:=k) gap,
    all_endpoint_newClass_actual_patterns (U:=U) (S:=S) (k:=k) gap,
    all_middle_newClass_actual_patterns (U:=U) (S:=S) (k:=k) gap,
    all_endpoint_newExtraClass_actual_patterns (U:=U) (S:=S) (k:=k) gap,
    all_first_existingMember_actual_patterns (U:=U) (S:=S) (k:=k) gap,
    all_extra_member_and_joint_class_patterns (U:=U) (S:=S) (k:=k) gap,
    all_nextOrdinary_actual_vertex_trials_residual (U:=U) (S:=S) (k:=k) gap,
    all_ordinary_actual_vertex_trials_residual (U:=U) (S:=S) (k:=k),
    actualIndependent_ordinaryTrials_residual (U:=U) (S:=S) (k:=k) gap] with A h_prefix h_split h_newEndpoint h_newMiddle h_newExtra h_firstMember h_extraMember h_nextOrdinary h_rest h_independent
  exact ⟨h_prefix,h_split,h_newEndpoint,h_newMiddle,h_newExtra,h_firstMember,h_extraMember,h_nextOrdinary,h_rest,h_independent⟩

end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.actualMasterTrialBanks_residual
