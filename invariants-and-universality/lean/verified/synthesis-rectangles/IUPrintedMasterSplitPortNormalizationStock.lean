import IUPrintedActualMasterSplitTrialsStock
universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
namespace CommonMiddleWindow
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {U : CommonMiddleWindow}
    {S : PrintedSchedule L a} {k : Rank a}

def splitVertexIncoming (q : Rank a) (h : q.1+1=k.1) (i : ℕ) :
    U.VertexQuotient S k k→U.BitQuotient S k q k h :=
  Quot.lift (fun z : VertexSite=>Quot.mk _ (z.1,z.2.1,z.2.2,i)) (by
    intro x y e
    apply Quot.sound
    rcases x with ⟨l,b,j⟩
    rcases y with ⟨l',c,j'⟩
    rcases e with e | ⟨w,hw,hw'⟩
    · apply Or.inl
      have hq : q.1<k.1 := (lt_add_one _).trans_eq h
      unfold vertexSiteOwner at e
      obtain ⟨rfl,e⟩ := Prod.mk.inj e
      change (U.endpointPair l).vertexOwner S k k b j=(U.endpointPair l).vertexOwner S k k c j' at e
      have hl : ∀ b,(U.endpointPair l).vertexOwner S k q b i=.prefix i := by intro s; simp [PairWindowSpec.vertexOwner,hq]
      simpa only [bitSiteOwner,printedPairEdgeMode_beforeSplit (le_rfl : k.1≤k.1),
        PairWindowSpec.bitOwner,hl] using congrArg (fun v=>(l,PrintedPairBitOwner.ordinary v (.prefix i))) e
    · rw [hw,hw']
      simp [bitSiteStep,U.switchWholeTower_perm_belowSplit S k q ((lt_add_one _).trans_eq h)])

theorem incomingSplitName_injective (gap : PrintedWidthTwo (L:=L) a)
    (q : Rank a) (h : q.1+1=k.1) :
    Injective (U.incomingPhysicalNameOnQuotient S gap k q h) := by
  intro x y
  refine Quot.inductionOn x (motive:=fun x=>U.incomingPhysicalNameOnQuotient S gap k q h x=
    U.incomingPhysicalNameOnQuotient S gap k q h y→x=y) ?_
  rintro ⟨l,b,j,i⟩
  refine Quot.inductionOn y (motive:=fun y=>U.incomingPhysicalNameOnQuotient S gap k q h (Quot.mk _ (l,b,j,i))=
    U.incomingPhysicalNameOnQuotient S gap k q h y→Quot.mk _ (l,b,j,i)=y) ?_
  rintro ⟨l',c,j',i'⟩
  intro e
  change PrintedExtendedJunctionBit.incoming (U.splitPhysicalName S k (l,b,j)) i=
    PrintedExtendedJunctionBit.incoming (U.splitPhysicalName S k (l',c,j')) i' at e
  obtain ⟨eName,eI⟩ := PrintedExtendedJunctionBit.incoming.inj e
  subst i'
  have eq := U.splitVertexQuotientName_injective S gap k
    (show U.splitPhysicalNameOnVertexQuotient S gap k (Quot.mk _ (l,b,j))=
      U.splitPhysicalNameOnVertexQuotient S gap k (Quot.mk _ (l',c,j')) from eName)
  exact congrArg (splitVertexIncoming q h i) eq

theorem commonSplitLowerOwner (l b : Bool) (p : (scheduleNode S k).physicalParent) (n : ℕ)
    (R : ActualSplitTrialReservoir U l b) (h : R.role=.common l) :
    (U.endpointPair l).vertexOwner S k k b (R.raw U S k p n)=
      .sharedSplit ((scheduleNode S k).physicalParentCode p) n ∧
    (U.endpointPair l).splitCommonRaw S k b (R.raw U S k p n) := by
  cases R with
  | commonEndpoint=>
    have e := U.rawEndpointSplit_position S k l p n
    change (U.endpointPair l).vertexOwner S k k l (U.rawEndpointCommonSplit S k l p n)=_ ∧ _
    refine ⟨?_,⟨n,e.2⟩⟩
    simpa [PairWindowSpec.vertexOwner,e.2,pairRawParentKey] using
      (congrArg (fun t=>PrintedVertexOwner.sharedSplit t n) e.1)
  | commonMiddle=>
    have e := U.rawMiddleSplit_position S k l p n
    change (U.endpointPair l).vertexOwner S k k (!l) (U.rawMiddleCommonSplit S k l p n)=_ ∧ _
    refine ⟨?_,⟨n,e.2⟩⟩
    simpa [PairWindowSpec.vertexOwner,e.2,pairRawParentKey] using
      (congrArg (fun t=>PrintedVertexOwner.sharedSplit t n) e.1)
  | middleD=>cases h
  | endpointPrivate h' =>cases h

theorem commonSplitOutgoingOwner_same (r : Rank a) (hr : r.1=k.1+1)
    (l b c : Bool) (p : (scheduleNode S k).physicalParent) (n i j : ℕ)
    (R : ActualSplitTrialReservoir U l b) (R' : ActualSplitTrialReservoir U l c)
    (hR : R.role=.common l) (hR' : R'.role=.common l)
    (hClass : (U.endpointPair l).firstClassKey S k r hr b i =
      (U.endpointPair l).firstClassKey S k r hr c j) :
    (R.outgoingSite p n r hr i : ActualMasterSite U S k) = R'.outgoingSite p n r hr j := by
  have eL := commonSplitLowerOwner l b p n R hR
  have eR := commonSplitLowerOwner l c p n R' hR'
  have same : (U.endpointPair l).bitOwner S k k r (printedPairEdgeMode k k r hr.symm)
       b i (R.raw U S k p n) =
      (U.endpointPair l).bitOwner S k k r (printedPairEdgeMode k k r hr.symm)
       c j (R'.raw U S k p n) := by
    simp [printedPairEdgeMode,hr,PairWindowSpec.bitOwner,eL.1,eL.2,eR.1,eR.2,hClass]
  exact congrArg (ActualMasterSite.bit (U:=U) (S:=S) (k:=k) k r hr.symm)
    (Quot.sound (Or.inl (Prod.ext rfl same)))



end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.incomingSplitName_injective