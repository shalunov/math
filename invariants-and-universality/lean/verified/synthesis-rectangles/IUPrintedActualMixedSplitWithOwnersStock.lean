import IUPrintedActualMiddleInfrastructureStock
universe u v
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option linter.style.haveILetI false
set_option maxHeartbeats 2800000

namespace CommonMiddleWindow
variable {L : LadderSystem.{u}} {a : Ordinal.{u}}

def incidentClassOfKind (U : CommonMiddleWindow) (l : Bool)
    (v : ActiveClassKind (U.endpointPair l).occurs (!l)) (n : ℕ) : U.IncidentClass l := by
  cases l
  · exact (v,n)
  · exact (v,n)

theorem incidentClassOfKind_code (U : CommonMiddleWindow) (l : Bool)
    (v : ActiveClassKind (U.endpointPair l).occurs (!l)) (n : ℕ) :
    U.incidentCode l (U.incidentClassOfKind l v n)=(decide (v.1=.twoSided),n) := by
  cases l <;> rfl

def rawMiddleCommonSplit (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k : Rank a)
    (l : Bool) (p : (scheduleNode S k).physicalParent) (n : ℕ) : ℕ :=
  (U.middleSplitPosition S k l).symm (p,middlePhysicalColumn.symm (.inl (l,n)))

def rawEndpointCommonSplit (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k : Rank a)
    (l : Bool) (p : (scheduleNode S k).physicalParent) (n : ℕ) : ℕ :=
  (U.endpointSplitPosition S k l).symm (p,⟨.inl n,trivial⟩)

def rawMiddlePrivateSplit (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k : Rank a)
    (l : Bool) (p : (scheduleNode S k).physicalParent) (n : ℕ) : ℕ :=
  (U.middleSplitPosition S k l).symm (p,.inr (.inr n))

def rawEndpointPrivateSplit (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k : Rank a)
    (l : Bool) (h : (U.endpointPair l).privatePart l=true)
    (p : (scheduleNode S k).physicalParent) (n : ℕ) : ℕ :=
  (U.endpointSplitPosition S k l).symm (p,⟨.inr n,h⟩)

theorem splitPhysicalName_middle_common_actual (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k : Rank a) (l : Bool) (p : (scheduleNode S k).physicalParent) (n : ℕ) :
    U.splitPhysicalName S k (l,!l,U.rawMiddleCommonSplit S k l p n)=
      .common l ((scheduleNode S k).physicalParentCode p) n := by
  cases l <;> simp [splitPhysicalName,middleSplitName,rawMiddleCommonSplit,middlePhysicalColumn]

theorem splitPhysicalName_endpoint_common_actual (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k : Rank a) (l : Bool) (p : (scheduleNode S k).physicalParent) (n : ℕ) :
    U.splitPhysicalName S k (l,l,U.rawEndpointCommonSplit S k l p n)=
      .common l ((scheduleNode S k).physicalParentCode p) n := by
  cases l <;> simp [splitPhysicalName,endpointSplitName,rawEndpointCommonSplit]

theorem splitPhysicalName_middle_private_actual (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k : Rank a) (l : Bool) (p : (scheduleNode S k).physicalParent) (n : ℕ) :
    U.splitPhysicalName S k (l,!l,U.rawMiddlePrivateSplit S k l p n)=
      .middleD ((scheduleNode S k).physicalParentCode p) n := by
  cases l <;> simp [splitPhysicalName,middleSplitName,rawMiddlePrivateSplit]

theorem splitPhysicalName_endpoint_private_actual (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k : Rank a) (l : Bool) (h : (U.endpointPair l).privatePart l=true)
    (p : (scheduleNode S k).physicalParent) (n : ℕ) :
    U.splitPhysicalName S k (l,l,U.rawEndpointPrivateSplit S k l h p n)=
      .endpointPrivate l ((scheduleNode S k).physicalParentCode p) n := by
  cases l <;> simp [splitPhysicalName,endpointSplitName,rawEndpointPrivateSplit]

theorem newMiddleFirstClass_lower_bit {U : CommonMiddleWindow} {S : PrintedSchedule L a} {k : Rank a}
    (background : U.GlobalBits S k) (gap : PrintedWidthTwo (L:=L) a)
    (A : PrintedThreeTowerBit→Bool) (q : Rank a) (hq : q.1=k.1+1) (l : Bool)
    (p : (scheduleNode S q).physicalParent) (κ : ActiveClassKind (U.endpointPair l).occurs (!l))
    (n : ℕ) (d : (scheduleNode S k).physicalParent) (w : ℕ) :
    let i := (U.middleSuccessorPosition S k q hq l).symm
      (p,U.trialMember l (U.incidentClassOfKind l κ n) 0 0)
    let j := U.rawMiddleCommonSplit S k l d w
    (background.useWindow gap A).atSite k q hq.symm (l,!l,i,j) =
      A (.common l ((scheduleNode S q).physicalParentCode p)
        (.middle (decide (κ.1=.twoSided))) n (Nat.pair ((scheduleNode S k).physicalParentCode d) w)) := by
  dsimp only
  rw [background.useWindow_first gap A q hq,U.firstPhysicalBitName_middle]
  simp only [actualMiddleFirstOwner,rawMiddleCommonSplit,Equiv.apply_symm_apply,
    globalMiddleColumn_other,PrintedThreeTowerBit.lowerMiddle,U.bitRow_classOn,U.trialMember_class,
    U.incidentClassOfKind_code]
  rfl

end CommonMiddleWindow
namespace CommonMiddleWindow
variable {L : LadderSystem.{u}} {a : Ordinal.{u}}

theorem rawEndpointSplit_position (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k : Rank a) (l : Bool) (p : (scheduleNode S k).physicalParent) (n : ℕ) :
    pairRawParentKey (U.endpointPair l) S k k l (U.rawEndpointCommonSplit S k l p n)=
      (scheduleNode S k).physicalParentCode p ∧
    ((U.endpointPair l).splitDigitRaw S k l (U.rawEndpointCommonSplit S k l p n)).1=.inl n := by
  have h := (U.endpointSplitPosition S k l).apply_symm_apply (p,⟨.inl n,trivial⟩)
  constructor
  · exact congrArg (fun d => (scheduleNode S k).physicalParentCode d.1) h
  · exact congrArg (fun d => d.2.1) h

theorem rawMiddleSplit_position (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k : Rank a) (l : Bool) (p : (scheduleNode S k).physicalParent) (n : ℕ) :
    pairRawParentKey (U.endpointPair l) S k k (!l) (U.rawMiddleCommonSplit S k l p n)=
      (scheduleNode S k).physicalParentCode p ∧
    ((U.endpointPair l).splitDigitRaw S k (!l) (U.rawMiddleCommonSplit S k l p n)).1=.inl n := by
  have h := (U.middleSplitPosition S k l).apply_symm_apply (p,middlePhysicalColumn.symm (.inl (l,n)))
  constructor
  · exact congrArg (fun d => (scheduleNode S k).physicalParentCode d.1) h
  · have hv := congrArg (fun d => ((if l then middleRightSplitView else middleLeftSplitView) d.2).1) h
    cases l
    · let hp : (U.leftPair.childAt k k true).Digit=SplitChildDigit (U.leftPair.privatePart true) :=
        congrArg PairChildSpec.Digit (show U.leftPair.childAt k k true=.split (U.leftPair.privatePart true) by simp [PairWindowSpec.childAt])
      let x := (actualPairRankPosition S U.leftPair k k true (U.rawMiddleCommonSplit S k false p n)).2
      change (middleLeftSplitView (middleLeftSplitView.symm
        (Equiv.cast (hp.trans (congrArg SplitChildDigit U.leftMiddlePrivate)) x))).1=.inl n at hv
      rw [Equiv.apply_symm_apply] at hv
      exact (splitCast_true_value hp U.leftMiddlePrivate x).symm.trans hv
    · let hp : (U.rightPair.childAt k k false).Digit=SplitChildDigit (U.rightPair.privatePart false) :=
        congrArg PairChildSpec.Digit (show U.rightPair.childAt k k false=.split (U.rightPair.privatePart false) by simp [PairWindowSpec.childAt])
      let x := (actualPairRankPosition S U.rightPair k k false (U.rawMiddleCommonSplit S k true p n)).2
      change (middleRightSplitView (middleRightSplitView.symm
        (Equiv.cast (hp.trans (congrArg SplitChildDigit U.rightMiddlePrivate)) x))).1=.inl n at hv
      rw [Equiv.apply_symm_apply] at hv
      exact (splitCast_true_value hp U.rightMiddlePrivate x).symm.trans hv

theorem firstPhysical_common_endpoint_raw (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k r : Rank a) (hr : r.1=k.1+1) (l : Bool)
    (p : (scheduleNode S k).physicalParent) (i n : ℕ) :
    U.firstPhysicalBitName S k r hr (l,l,i,U.rawEndpointCommonSplit S k l p n)=
      commonFirstPhysical l ((U.endpointPair l).firstClassKey S k r hr l i)
        ((scheduleNode S k).physicalParentCode p) n := by
  rw [U.firstPhysicalBitName_common _ _ _ _ _ _ _ _ _ (U.rawEndpointSplit_position S k l p n).2,
    (U.rawEndpointSplit_position S k l p n).1]

theorem firstPhysical_common_middle_raw (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k r : Rank a) (hr : r.1=k.1+1) (l : Bool)
    (p : (scheduleNode S k).physicalParent) (i n : ℕ) :
    U.firstPhysicalBitName S k r hr (l,!l,i,U.rawMiddleCommonSplit S k l p n)=
      commonFirstPhysical l ((U.endpointPair l).firstClassKey S k r hr (!l) i)
        ((scheduleNode S k).physicalParentCode p) n := by
  rw [U.firstPhysicalBitName_common _ _ _ _ _ _ _ _ _ (U.rawMiddleSplit_position S k l p n).2,
    (U.rawMiddleSplit_position S k l p n).1]

theorem firstPhysical_private_middle_raw (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k r : Rank a) (hr : r.1=k.1+1) (l : Bool)
    (p : (scheduleNode S k).physicalParent) (i n : ℕ) :
    U.firstPhysicalBitName S k r hr (l,!l,i,U.rawMiddlePrivateSplit S k l p n)=
      .middlePrivate (U.bitRow ((scheduleNode S r).physicalParentCode
        (U.middleSuccessorPosition S k r hr l i).1) (U.middleSuccessorPosition S k r hr l i).2)
        (Nat.pair ((scheduleNode S k).physicalParentCode p) n) := by
  cases l <;>
    simp [CommonMiddleWindow.firstPhysicalBitName,actualMiddleFirstOwner,rawMiddlePrivateSplit,
      middleGlobalSplit,middlePhysicalColumn,PrintedThreeTowerBit.lowerMiddle]

theorem firstPhysical_private_endpoint_raw (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k r : Rank a) (hr : r.1=k.1+1) (l : Bool) (h : (U.endpointPair l).privatePart l=true)
    (p : (scheduleNode S k).physicalParent) (i n : ℕ) :
    U.firstPhysicalBitName S k r hr (l,l,i,U.rawEndpointPrivateSplit S k l h p n)=
      .endpointPrivate l (U.endpointBitRow l ((scheduleNode S r).physicalParentCode
        (U.endpointSuccessorPosition S k r hr l i).1) (U.endpointSuccessorPosition S k r hr l i).2)
        (Nat.pair ((scheduleNode S k).physicalParentCode p) n) := by
  cases l <;>
    simp [CommonMiddleWindow.firstPhysicalBitName,actualEndpointFirstOwner,rawEndpointPrivateSplit,
      endpointGlobalSplit,PrintedThreeTowerBit.lowerEndpoint]

end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.newMiddleFirstClass_lower_bit
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.splitPhysicalName_endpoint_private_actual

#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.firstPhysical_private_middle_raw
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
namespace CommonMiddleWindow
variable {L : LadderSystem.{u}} {a : Ordinal.{u}}

theorem splitPhysicalNameOnVertexQuotient_congr (U : CommonMiddleWindow)
    (S : PrintedSchedule L a) (gap : PrintedWidthTwo (L:=L) a) (k : Rank a)
    (s t : VertexSite) (e : U.vertexSiteStep S k k s t) :
    U.splitPhysicalName S k s=U.splitPhysicalName S k t := by
  rcases s with ⟨l,b,i⟩
  rcases t with ⟨l',c,j⟩
  rcases e with e | ⟨n,en,em⟩
  · have el : l=l' := congrArg Prod.fst e
    subst l'
    exact U.splitPhysicalName_respectsLocalOwners S k l b c i j (congrArg Prod.snd e)
  · rw [en,em]
    exact U.splitPhysicalName_middleSwitch S gap k n

def splitPhysicalNameOnVertexQuotient (U : CommonMiddleWindow)
    (S : PrintedSchedule L a) (gap : PrintedWidthTwo (L:=L) a) (k : Rank a) :
    U.VertexQuotient S k k→PrintedSplitDatum :=
  Quot.lift (U.splitPhysicalName S k) (U.splitPhysicalNameOnVertexQuotient_congr S gap k)

end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.splitPhysicalNameOnVertexQuotient
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section

namespace CommonMiddleWindow
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {U : CommonMiddleWindow}
    {S : PrintedSchedule L a} {k : Rank a}

def GlobalBits.useIncomingSplit (background : U.GlobalBits S k) (gap : PrintedWidthTwo (L:=L) a)
    (A : PrintedExtendedJunctionBit→Bool) : U.GlobalBits S k := by
  intro q r h x
  by_cases he : r=k
  · subst r
    exact A (U.incomingPhysicalNameOnQuotient S gap k q h x)
  · exact background q r h x

theorem GlobalBits.useIncomingSplit_reads (background : U.GlobalBits S k) (gap : PrintedWidthTwo (L:=L) a)
    (A : PrintedExtendedJunctionBit→Bool) (q : Rank a) (h : q.1+1=k.1) (s : BitSite) :
    (background.useIncomingSplit gap A).atSite q k h s=
      A (.incoming (U.splitPhysicalName S k (s.1,s.2.1,s.2.2.1)) s.2.2.2) := by
  unfold GlobalBits.atSite GlobalBits.useIncomingSplit
  rw [dite_eq_left rfl]
  rfl

theorem GlobalBits.useIncomingSplit_elsewhere (background : U.GlobalBits S k) (gap : PrintedWidthTwo (L:=L) a)
    (A : PrintedExtendedJunctionBit→Bool) (q r : Rank a) (h : q.1+1=r.1) (hr : r≠k) (s : BitSite) :
    (background.useIncomingSplit gap A).atSite q r h s=background.atSite q r h s := by
  unfold GlobalBits.atSite GlobalBits.useIncomingSplit
  rw [dite_eq_right hr]

def GlobalBits.useExtendedWindow (background : U.GlobalBits S k) (gap : PrintedWidthTwo (L:=L) a)
    (A : PrintedExtendedJunctionBit→Bool) : U.GlobalBits S k :=
  (background.useWindow gap (fun z=>A (.window z))).useIncomingSplit gap A

theorem GlobalBits.useExtendedWindow_incoming (background : U.GlobalBits S k)
    (gap : PrintedWidthTwo (L:=L) a) (A : PrintedExtendedJunctionBit→Bool)
    (q : Rank a) (h : q.1+1=k.1) (s : BitSite) :
    (background.useExtendedWindow gap A).atSite q k h s=
      A (.incoming (U.splitPhysicalName S k (s.1,s.2.1,s.2.2.1)) s.2.2.2) :=
  (background.useWindow gap (fun z=>A (.window z))).useIncomingSplit_reads gap A q h s

theorem GlobalBits.useExtendedWindow_first (background : U.GlobalBits S k) (gap : PrintedWidthTwo (L:=L) a)
    (A : PrintedExtendedJunctionBit→Bool) (r : Rank a) (h : r.1=k.1+1) (s : BitSite) :
    (background.useExtendedWindow gap A).atSite k r h.symm s=
      A (.window (U.firstPhysicalBitName S k r h s)) := by
  have hr : r≠k := fun e=>(lt_add_one k.1).ne ((congrArg Subtype.val e).symm.trans h)
  unfold GlobalBits.useExtendedWindow
  rw [GlobalBits.useIncomingSplit_elsewhere _ _ _ _ _ _ hr,GlobalBits.useWindow_first]

theorem GlobalBits.useExtendedWindow_next (background : U.GlobalBits S k) (gap : PrintedWidthTwo (L:=L) a)
    (A : PrintedExtendedJunctionBit→Bool) (q r : Rank a) (h : q.1+1=r.1)
    (hq : q.1=k.1+1) (hr : r.1=k.1+2) (s : BitSite) :
    (background.useExtendedWindow gap A).atSite q r h s=
      A (.window (U.nextPhysicalBitName S k q r hq hr s)) := by
  have hh : k.1<r.1 := ((lt_add_one k.1).trans_eq hq.symm).trans ((lt_add_one q.1).trans_eq h)
  have hne : r≠k := fun e=>hh.ne (congrArg Subtype.val e).symm
  unfold GlobalBits.useExtendedWindow
  rw [GlobalBits.useIncomingSplit_elsewhere _ _ _ _ _ _ hne,GlobalBits.useWindow_next _ _ _ _ _ _ hq hr]

end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.GlobalBits.useExtendedWindow_incoming
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.GlobalBits.useExtendedWindow_next

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
open CommonMiddleWindow

inductive PrintedSplitRole
  | common (side : Bool) | middleD | endpointPrivate (side : Bool)
  deriving DecidableEq

def PrintedSplitRole.at (a n : ℕ) : PrintedSplitRole→PrintedSplitDatum
  | .common l=>.common l a n
  | .middleD=>.middleD a n
  | .endpointPrivate l=>.endpointPrivate l a n

@[simp] theorem PrintedSplitRole.at_index (v : PrintedSplitRole) (a n : ℕ) :
    (v.at a n).index=n := by cases v <;> rfl

inductive PrintedSplitUpperPort
  | common (side : Bool) (c : PrintedFirstClassKey)
  | middleD (row : PrintedJunctionMiddleMember)
  | endpointPrivate (side : Bool) (row : PrintedJunctionEndMember)
  deriving DecidableEq

def PrintedSplitUpperPort.bit (a n : ℕ) : PrintedSplitUpperPort→PrintedThreeTowerBit
  | .common l c=>commonFirstPhysical l c a n
  | .middleD w=>.middlePrivate w (Nat.pair a n)
  | .endpointPrivate l w=>.endpointPrivate l w (Nat.pair a n)

theorem splitPort_pairKindInMiddle_injective (l : Bool) : Injective (pairKindInMiddle l) := by
  cases l <;> intro x y h <;> cases x <;> cases y <;> simp_all [pairKindInMiddle]

theorem PrintedSplitUpperPort.bit_injective (a n : ℕ) :
    Injective (PrintedSplitUpperPort.bit a n) := by
  rintro (⟨l,⟨p,c,j⟩⟩ | w | ⟨l,w⟩) (⟨l',⟨p',c',j'⟩⟩ | w' | ⟨l',w'⟩) h <;>
    simp_all [bit,commonFirstPhysical]
  obtain ⟨rfl,_,hκ,_⟩ := h
  exact splitPort_pairKindInMiddle_injective _ hκ

@[simp] theorem PrintedSplitUpperPort.bit_number (a n : ℕ) (p : PrintedSplitUpperPort) :
    (PrintedExtendedJunctionBit.window (p.bit a n)).splitTrialNumber=n := by
  cases p <;> exact congrArg Prod.snd (Nat.unpair_pair a n)

abbrev PrintedMixedSplitCoordinate := PrintedExtendedJunctionBit ⊕ (PrintedSplitDatum ⊕ PrintedSplitDatum)

abbrev printedMixedSplitFibre : PrintedMixedSplitCoordinate→Type
  | .inl _=>Bool
  | .inr (.inl _)=>PrintedCantor
  | .inr (.inr _)=>ℕ→ℕ

instance printedMixedSplitFibre_topology (i : PrintedMixedSplitCoordinate) :
    TopologicalSpace (printedMixedSplitFibre i) := by
  rcases i with _ | _ | _ <;> dsimp [printedMixedSplitFibre] <;> infer_instance

abbrev PrintedMixedSplitTable := (i : PrintedMixedSplitCoordinate)→printedMixedSplitFibre i

def PrintedMixedSplitCoordinate.index : PrintedMixedSplitCoordinate→ℕ
  | .inl d=>d.splitTrialNumber
  | .inr (.inl d) | .inr (.inr d)=>d.index

inductive PrintedMixedSplitPort
  | incoming (i : ℕ)
  | outgoing (p : PrintedSplitUpperPort)
  | payload
  | path
  deriving DecidableEq

def PrintedMixedSplitPort.coordinate (v : PrintedSplitRole) (a n : ℕ) :
    PrintedMixedSplitPort→PrintedMixedSplitCoordinate
  | .incoming i=>.inl (.incoming (v.at a n) i)
  | .outgoing p=>.inl (.window (p.bit a n))
  | .payload=>.inr (.inl (v.at a n))
  | .path=>.inr (.inr (v.at a n))

theorem PrintedMixedSplitPort.coordinate_injective (v : PrintedSplitRole) (a n : ℕ) :
    Injective (PrintedMixedSplitPort.coordinate v a n) := by
  intro x y h
  cases x <;> cases y <;>
    simp_all [PrintedMixedSplitPort.coordinate,(PrintedSplitUpperPort.bit_injective a n).eq_iff]

@[simp] theorem PrintedMixedSplitPort.coordinate_index (v : PrintedSplitRole) (a n : ℕ)
    (p : PrintedMixedSplitPort) : (p.coordinate v a n).index=n := by
  cases p with
  | outgoing p=>exact p.bit_number a n
  | _=>exact v.at_index a n

theorem residual_printedMixedSplitPorts (v : PrintedSplitRole) (a : ℕ)
    (F : Finset PrintedMixedSplitPort)
    (G : ∀ n, (j : F)→Set (printedMixedSplitFibre (j.1.coordinate v a n)))
    (hG : ∀ n j,IsOpen (G n j)) (hne : ∀ n j,(G n j).Nonempty) :
    {D : PrintedMixedSplitTable | ∀ N, ∃ n≥N, ∀ j,D (j.1.coordinate v a n)∈G n j}∈residual _ := by
  refine eventually_countable_forall.mpr fun N=>?_ 
  exact printedMixedFreshTrial_residual printedMixedSplitFibre
    (fun n (j : F)=>j.1.coordinate v a n) G hG hne
    (fun n=> (PrintedMixedSplitPort.coordinate_injective v a n).comp Subtype.val_injective)
    PrintedMixedSplitCoordinate.index (fun n j=>j.1.coordinate_index v a n) N

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.residual_printedMixedSplitPorts
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
namespace CommonMiddleWindow
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {U : CommonMiddleWindow}
    {S : PrintedSchedule L a} {k : Rank a}

inductive ActualSplitTrialReservoir (U : CommonMiddleWindow) : Bool→Bool→Type
  | commonEndpoint (l : Bool) : ActualSplitTrialReservoir U l l
  | commonMiddle (l : Bool) : ActualSplitTrialReservoir U l (!l)
  | middleD (l : Bool) : ActualSplitTrialReservoir U l (!l)
  | endpointPrivate (l : Bool) (h : (U.endpointPair l).privatePart l=true) :
      ActualSplitTrialReservoir U l l

def ActualSplitTrialReservoir.role : {l b : Bool}→
    ActualSplitTrialReservoir U l b→PrintedSplitRole
  | _,_,.commonEndpoint l | _,_,.commonMiddle l=>.common l
  | _,_,.middleD _=>.middleD
  | _,_,.endpointPrivate l _=>.endpointPrivate l

def ActualSplitTrialReservoir.raw (U : CommonMiddleWindow)
    (S : PrintedSchedule L a) (k : Rank a) (p : (scheduleNode S k).physicalParent)
    (n : ℕ) : {l b : Bool}→ActualSplitTrialReservoir U l b→ℕ
  | _,_,.commonEndpoint l=>U.rawEndpointCommonSplit S k l p n
  | _,_,.commonMiddle l=>U.rawMiddleCommonSplit S k l p n
  | _,_,.middleD l=>U.rawMiddlePrivateSplit S k l p n
  | _,_,.endpointPrivate l h=>U.rawEndpointPrivateSplit S k l h p n

theorem ActualSplitTrialReservoir.raw_identity {l b : Bool}
    (R : ActualSplitTrialReservoir U l b) (p : (scheduleNode S k).physicalParent) (n : ℕ) :
    U.splitPhysicalName S k (l,b,R.raw U S k p n)=R.role.at ((scheduleNode S k).physicalParentCode p) n := by
  cases R
  · exact U.splitPhysicalName_endpoint_common_actual S k _ p n
  · exact U.splitPhysicalName_middle_common_actual S k _ p n
  · exact U.splitPhysicalName_middle_private_actual S k _ p n
  · exact U.splitPhysicalName_endpoint_private_actual S k _ _ p n

def ActualSplitTrialReservoir.upperPort (S : PrintedSchedule L a) (k : Rank a) :
    {l b : Bool}→ActualSplitTrialReservoir U l b→(r : Rank a)→(r.1=k.1+1)→ℕ→PrintedSplitUpperPort
  | _,_,.commonEndpoint l,r,h,i=>.common l ((U.endpointPair l).firstClassKey S k r h l i)
  | _,_,.commonMiddle l,r,h,i=>.common l ((U.endpointPair l).firstClassKey S k r h (!l) i)
  | _,_,.middleD l,r,h,i=> .middleD (U.bitRow
      ((scheduleNode S r).physicalParentCode (U.middleSuccessorPosition S k r h l i).1)
      (U.middleSuccessorPosition S k r h l i).2)
  | _,_,.endpointPrivate l _,r,h,i=> .endpointPrivate l (U.endpointBitRow l
      ((scheduleNode S r).physicalParentCode (U.endpointSuccessorPosition S k r h l i).1)
      (U.endpointSuccessorPosition S k r h l i).2)

theorem ActualSplitTrialReservoir.upperPort_identity {l b : Bool}
    (R : ActualSplitTrialReservoir U l b) (r : Rank a) (h : r.1=k.1+1)
    (p : (scheduleNode S k).physicalParent) (i n : ℕ) :
    U.firstPhysicalBitName S k r h (l,b,i,R.raw U S k p n)=
      (ActualSplitTrialReservoir.upperPort S k R r h i).bit ((scheduleNode S k).physicalParentCode p) n := by
  cases R
  · exact U.firstPhysical_common_endpoint_raw S k r h _ p i n
  · exact U.firstPhysical_common_middle_raw S k r h _ p i n
  · exact U.firstPhysical_private_middle_raw S k r h _ p i n
  · exact U.firstPhysical_private_endpoint_raw S k r h _ _ p i n

def GlobalDiagramFields.useMixedSplitTable (G : U.GlobalDiagramFields S k)
    (gap : PrintedWidthTwo (L:=L) a) (A : PrintedMixedSplitTable) : U.GlobalDiagramFields S k where
  bits := G.bits.useExtendedWindow gap fun d=>A (.inl d)
  payload := by
    intro r h x
    by_cases hr : r=k
    · subst r
      exact A (.inr (.inl (U.splitPhysicalNameOnVertexQuotient S gap k x)))
    · exact G.payload r h x
  paths := by
    intro r h x
    by_cases hr : r=k
    · subst r
      exact A (.inr (.inr (U.splitPhysicalNameOnVertexQuotient S gap k x)))
    · exact G.paths r h x

theorem GlobalDiagramFields.useMixedSplit_atPayload (G : U.GlobalDiagramFields S k)
    (gap : PrintedWidthTwo (L:=L) a) (A : PrintedMixedSplitTable) {l b : Bool}
    (R : ActualSplitTrialReservoir U l b) (p : (scheduleNode S k).physicalParent) (n : ℕ)
    (h : k.1=0) :
    (G.useMixedSplitTable gap A).rawEntry l b k (R.raw U S k p n) (.base h)=
      A (PrintedMixedSplitPort.payload.coordinate R.role ((scheduleNode S k).physicalParentCode p) n) := by
  change (if e : k=k then _ else _) = _
  rw [dite_eq_left rfl]
  change A (.inr (.inl (U.splitPhysicalName S k (l,b,R.raw U S k p n))))=_
  rw [R.raw_identity p n]
  rfl

theorem GlobalDiagramFields.useMixedSplit_atPath (G : U.GlobalDiagramFields S k)
    (gap : PrintedWidthTwo (L:=L) a) (A : PrintedMixedSplitTable) {l b : Bool}
    (R : ActualSplitTrialReservoir U l b) (p : (scheduleNode S k).physicalParent) (n : ℕ)
    (h : IsSuccLimit k.1) :
    (G.useMixedSplitTable gap A).rawPath k h l b (R.raw U S k p n)=
      A (PrintedMixedSplitPort.path.coordinate R.role ((scheduleNode S k).physicalParentCode p) n) := by
  simp only [GlobalDiagramFields.rawPath,U.switchWholeTower_path_fixed S k k h le_rfl,ite_self]
  change (if e : k=k then _ else _) = _
  rw [dite_eq_left rfl]
  change A (.inr (.inr (U.splitPhysicalName S k (l,b,R.raw U S k p n))))=_
  rw [R.raw_identity p n]
  rfl

theorem GlobalDiagramFields.useMixedSplit_atIncoming (G : U.GlobalDiagramFields S k)
    (gap : PrintedWidthTwo (L:=L) a) (A : PrintedMixedSplitTable) {l b : Bool}
    (R : ActualSplitTrialReservoir U l b) (p : (scheduleNode S k).physicalParent) (n : ℕ)
    (q : Rank a) (h : q.1+1=k.1) (i : ℕ) :
    (G.useMixedSplitTable gap A).bits.atSite q k h (l,b,R.raw U S k p n,i)=
      A ((PrintedMixedSplitPort.incoming i).coordinate R.role ((scheduleNode S k).physicalParentCode p) n) := by
  change (G.bits.useExtendedWindow gap (fun d=>A (.inl d))).atSite q k h (l,b,R.raw U S k p n,i)=_
  rw [G.bits.useExtendedWindow_incoming gap, R.raw_identity p n]
  rfl

theorem GlobalDiagramFields.useMixedSplit_atOutgoing (G : U.GlobalDiagramFields S k)
    (gap : PrintedWidthTwo (L:=L) a) (A : PrintedMixedSplitTable) {l b : Bool}
    (R : ActualSplitTrialReservoir U l b) (p : (scheduleNode S k).physicalParent) (n : ℕ)
    (r : Rank a) (h : r.1=k.1+1) (i : ℕ) :
    (G.useMixedSplitTable gap A).bits.atSite k r h.symm (l,b,i,R.raw U S k p n)=
      A ((PrintedMixedSplitPort.outgoing (ActualSplitTrialReservoir.upperPort S k R r h i)).coordinate
        R.role ((scheduleNode S k).physicalParentCode p) n) := by
  change (G.bits.useExtendedWindow gap (fun d=>A (.inl d))).atSite k r h.symm (l,b,i,R.raw U S k p n)=_
  rw [G.bits.useExtendedWindow_first gap _ r h, R.upperPort_identity r h p i n]
  rfl

end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.GlobalDiagramFields.useMixedSplit_atOutgoing
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
namespace CommonMiddleWindow
variable {L : LadderSystem.{u}} {a : Ordinal.{u}}

theorem endpointSplitName_injective (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k : Rank a) (l : Bool) : Injective (U.endpointSplitName S k l) := by
  intro i j h
  apply (U.endpointSplitPosition S k l).injective
  let x := U.endpointSplitPosition S k l i
  let y := U.endpointSplitPosition S k l j
  change x=y
  change (match x.2.1 with
    | .inl n=>PrintedSplitDatum.common l ((scheduleNode S k).physicalParentCode x.1) n
    | .inr n=>PrintedSplitDatum.endpointPrivate l ((scheduleNode S k).physicalParentCode x.1) n)=
    (match y.2.1 with
    | .inl n=>PrintedSplitDatum.common l ((scheduleNode S k).physicalParentCode y.1) n
    | .inr n=>PrintedSplitDatum.endpointPrivate l ((scheduleNode S k).physicalParentCode y.1) n) at h
  apply Prod.ext
  · cases ex : x.2.1 <;> cases ey : y.2.1 <;> simp [ex,ey,(scheduleNode S k).physicalParentCode.injective.eq_iff] at h <;>
      exact h.1
  · apply Subtype.val_injective
    cases ex : x.2.1 <;> cases ey : y.2.1 <;>
      simp [ex,ey,(scheduleNode S k).physicalParentCode.injective.eq_iff] at h <;>
      simp [h.2]

theorem middleSplitName_injective (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k : Rank a) (l : Bool) : Injective (U.middleSplitName S k l) := by
  intro i j h
  apply (U.middleSplitPosition S k l).injective
  let x := U.middleSplitPosition S k l i
  let y := U.middleSplitPosition S k l j
  change x=y
  change (match x.2 with
    | .inl n=>PrintedSplitDatum.common false ((scheduleNode S k).physicalParentCode x.1) n
    | .inr (.inl n)=>PrintedSplitDatum.common true ((scheduleNode S k).physicalParentCode x.1) n
    | .inr (.inr n)=>PrintedSplitDatum.middleD ((scheduleNode S k).physicalParentCode x.1) n)=
    (match y.2 with
    | .inl n=>PrintedSplitDatum.common false ((scheduleNode S k).physicalParentCode y.1) n
    | .inr (.inl n)=>PrintedSplitDatum.common true ((scheduleNode S k).physicalParentCode y.1) n
    | .inr (.inr n)=>PrintedSplitDatum.middleD ((scheduleNode S k).physicalParentCode y.1) n) at h
  cases ex : x.2 with
  | inl i'=>
    rcases ey : y.2 with j' | j' | j' <;>
      simp [ex,ey,(scheduleNode S k).physicalParentCode.injective.eq_iff] at h
    exact Prod.ext h.1 (by simp [ex,ey,h.2])
  | inr i'=>
    cases i' <;>
      (rcases ey : y.2 with j' | j' | j' <;>
        simp [ex,ey,(scheduleNode S k).physicalParentCode.injective.eq_iff] at h
       exact Prod.ext h.1 (by simp [ex,ey,h.2]))

theorem splitName_sharedCommon_raw (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k : Rank a)
    (l : Bool) (p : (scheduleNode S k).physicalParent) (n : ℕ) :
    Quot.mk (U.vertexSiteStep S k k) (l,l,U.rawEndpointCommonSplit S k l p n)=
      Quot.mk (U.vertexSiteStep S k k) (l,!l,U.rawMiddleCommonSplit S k l p n) := by
  apply U.vertexQuotient_shared
  have h₁ := U.rawEndpointSplit_position S k l p n
  have h₂ := U.rawMiddleSplit_position S k l p n
  simp only [PairWindowSpec.vertexOwner,lt_irrefl,ite_false,ite_true,h₁.2,h₂.2]
  exact congrArg (fun t=>PrintedVertexOwner.sharedSplit t n) (h₁.1.trans h₂.1.symm)

theorem splitName_endpoint_middle_equal (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k : Rank a) (l : Bool) (i j : ℕ)
    (e : U.endpointSplitName S k l i=U.middleSplitName S k l j) :
    Quot.mk (U.vertexSiteStep S k k) (l,l,i)=Quot.mk (U.vertexSiteStep S k k) (l,!l,j) := by
  let p := (U.endpointSplitPosition S k l i).1
  have h (n : ℕ) (hp : U.endpointSplitName S k l i=.common l ((scheduleNode S k).physicalParentCode p) n) :
      Quot.mk (U.vertexSiteStep S k k) (l,l,i)=Quot.mk (U.vertexSiteStep S k k) (l,!l,j) := by
    have he := U.splitPhysicalName_endpoint_common_actual S k l p n
    have hm := U.splitPhysicalName_middle_common_actual S k l p n
    have he' : U.endpointSplitName S k l (U.rawEndpointCommonSplit S k l p n)=
        .common l ((scheduleNode S k).physicalParentCode p) n := by cases l <;> exact he
    have hm' : U.middleSplitName S k l (U.rawMiddleCommonSplit S k l p n)=
        .common l ((scheduleNode S k).physicalParentCode p) n := by cases l <;> exact hm
    rw [U.endpointSplitName_injective S k l (hp.trans he'.symm),
      U.middleSplitName_injective S k l (e.symm.trans (hp.trans hm'.symm))]
    exact U.splitName_sharedCommon_raw S k l p n
  cases hx : (U.endpointSplitPosition S k l i).2.1 with
  | inl n=>
    apply h n
    simp [endpointSplitName,p,hx]
  | inr n=>
    rcases hy : (U.middleSplitPosition S k l j).2 with t | t | t <;>
      simp [endpointSplitName,middleSplitName,hx,hy] at e

theorem splitName_opposite_endpoints_disjoint (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k : Rank a) (i j : ℕ) : U.endpointSplitName S k false i≠U.endpointSplitName S k true j := by
  intro e
  unfold endpointSplitName at e
  cases hi : (U.endpointSplitPosition S k false i).2.1 <;>
    cases hj : (U.endpointSplitPosition S k true j).2.1 <;> simp [hi,hj] at e

theorem splitVertexQuotientName_injective (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (gap : PrintedWidthTwo (L:=L) a) (k : Rank a) :
    Injective (U.splitPhysicalNameOnVertexQuotient S gap k) := by
  intro x y
  refine Quot.ind (β:=fun x=>U.splitPhysicalNameOnVertexQuotient S gap k x=
    U.splitPhysicalNameOnVertexQuotient S gap k y→x=y) ?_ x
  rintro ⟨l,b,i⟩
  refine Quot.ind (β:=fun y=>U.splitPhysicalNameOnVertexQuotient S gap k (Quot.mk _ (l,b,i))=
    U.splitPhysicalNameOnVertexQuotient S gap k y→Quot.mk _ (l,b,i)=y) ?_ y
  rintro ⟨m,c,j⟩
  let W := (U.switchWholeTower S k).perm k
  have hn (i : ℕ) : U.middleSplitName S k false i=U.middleSplitName S k true (W i) :=
    U.splitPhysicalName_middleSwitch S gap k i
  have hw (i : ℕ) : Quot.mk (U.vertexSiteStep S k k) (false,true,i)=
      Quot.mk (U.vertexSiteStep S k k) (true,false,W i) := U.vertexQuotient_middle S k k i
  have hn' (j : ℕ) : U.middleSplitName S k false (W.symm j)=U.middleSplitName S k true j := by
    rw [hn,W.apply_symm_apply]
  have hw' (j : ℕ) : Quot.mk (U.vertexSiteStep S k k) (false,true,W.symm j)=
      Quot.mk (U.vertexSiteStep S k k) (true,false,j) := by rw [hw,W.apply_symm_apply]
  cases l <;> cases b <;> cases m <;> cases c <;>
    simp only [splitPhysicalNameOnVertexQuotient,splitPhysicalName]
  · intro e; rw [U.endpointSplitName_injective S k false e]
  · exact U.splitName_endpoint_middle_equal S k false i j
  · intro e; rw [←hw']; exact U.splitName_endpoint_middle_equal S k false i _ (e.trans (hn' j).symm)
  · exact fun e=>(U.splitName_opposite_endpoints_disjoint S k i j e).elim
  · intro e; exact (U.splitName_endpoint_middle_equal S k false j i e.symm).symm
  · intro e; rw [U.middleSplitName_injective S k false e]
  · intro e; rw [←hw']; rw [U.middleSplitName_injective S k false (e.trans (hn' j).symm)]
  · intro e; rw [hw]; exact (U.splitName_endpoint_middle_equal S k true j _ (e.symm.trans (hn i))).symm
  · intro e; rw [←hw']; exact (U.splitName_endpoint_middle_equal S k false j _ (e.symm.trans (hn' i).symm)).symm
  · intro e; rw [←hw']; rw [U.middleSplitName_injective S k false ((hn' i).trans e)]
  · intro e; rw [U.middleSplitName_injective S k true e]
  · intro e; exact (U.splitName_endpoint_middle_equal S k true j i e.symm).symm
  · exact fun e=>(U.splitName_opposite_endpoints_disjoint S k j i e.symm).elim
  · intro e; rw [hw]; exact U.splitName_endpoint_middle_equal S k true i _ (e.trans (hn j))
  · exact U.splitName_endpoint_middle_equal S k true i j
  · intro e; rw [U.endpointSplitName_injective S k true e]

end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.splitVertexQuotientName_injective