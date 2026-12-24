import IUPrintedActualMasterAllSplitStock
import IUPrintedActualOrdinaryVertexTrialsStock
universe u

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section

theorem PairWindowSpec.firstClassKey_injective_of_singleton {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k r : Rank a) (hr : r.1=k.1+1) (s : Bool)
    (hp : P.privatePart s=false) :
    Injective (P.firstClassKey S k r hr s) := by
  intro i j h
  apply (actualPairRankPosition S P k r s).injective
  apply Prod.ext
  · exact (scheduleNode S r).physicalParentCode.injective (congrArg Prod.fst h)
  · apply (Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_firstSuccessor k r hr s))).injective
    have e : (!(P.privatePart s))=true := by simp [hp]
    apply firstSuccessorClassOwner_singleton (side:=s) e
    exact congrArg Prod.snd h

namespace CommonMiddleWindow
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {U : CommonMiddleWindow}
    {S : PrintedSchedule L a} {k : Rank a}

def endpointOrdinarySplitReservoir (U : CommonMiddleWindow) (l : Bool) :
    ActualSplitTrialReservoir U l l :=
  if h : (U.endpointPair l).privatePart l=true then .endpointPrivate l h
  else .commonEndpoint l

theorem endpointOrdinarySplitReservoir_raw_inj (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k : Rank a) (l : Bool) (p : (scheduleNode S k).physicalParent) :
    Injective (fun n=>(U.endpointOrdinarySplitReservoir l).raw U S k p n) := by
  intro i j e
  have h := congrArg (fun u=>U.splitPhysicalName S k (l,l,u)) e
  rw [(U.endpointOrdinarySplitReservoir l).raw_identity p i,
    (U.endpointOrdinarySplitReservoir l).raw_identity p j] at h
  exact ((U.endpointOrdinarySplitReservoir l).role.at_index _ i).symm.trans
    ((congrArg PrintedSplitDatum.index h).trans ((U.endpointOrdinarySplitReservoir l).role.at_index _ j))

theorem endpointOrdinarySplitReservoir_parent (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k : Rank a) (l : Bool) (p : (scheduleNode S k).physicalParent) (n : ℕ) :
    (scheduleNode S k).parentSlot ((U.endpointOrdinarySplitReservoir l).raw U S k p n)=p := by
  rw [←NodeChart.pairPosition_parentSlot _ ((U.endpointPair l).childAt k k l)]
  unfold endpointOrdinarySplitReservoir
  by_cases he : (U.endpointPair l).privatePart l=true
  · rw [dite_eq_left he]
    exact congrArg Prod.fst ((U.endpointSplitPosition S k l).apply_symm_apply (p,⟨.inr n,he⟩))
  · rw [dite_eq_right he]
    exact congrArg Prod.fst ((U.endpointSplitPosition S k l).apply_symm_apply (p,⟨.inl n,trivial⟩))

theorem endpointOrdinarySplitReservoir_upperPort_inj (U : CommonMiddleWindow) (S : PrintedSchedule L a)
    (k r : Rank a) (h : r.1=k.1+1) (l : Bool) :
    Injective (fun i=>(U.endpointOrdinarySplitReservoir l).upperPort S k r h i) := by
  intro i j e
  unfold endpointOrdinarySplitReservoir at e
  by_cases he : (U.endpointPair l).privatePart l=true
  · rw [dite_eq_left he] at e
    change PrintedSplitUpperPort.endpointPrivate l _=PrintedSplitUpperPort.endpointPrivate l _ at e
    apply (U.endpointSuccessorPosition S k r h l).injective
    exact U.endpointRow_jointInjective l (scheduleNode S r).physicalParentCode
      ((PrintedSplitUpperPort.endpointPrivate.inj e).2)
  · rw [dite_eq_right he] at e
    change PrintedSplitUpperPort.common l _=PrintedSplitUpperPort.common l _ at e
    exact (U.endpointPair l).firstClassKey_injective_of_singleton S k r h l (Bool.eq_false_iff.mpr he)
      ((PrintedSplitUpperPort.common.inj e).2)

end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.endpointOrdinarySplitReservoir_upperPort_inj
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option linter.style.haveILetI false
namespace CommonMiddleWindow
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {U : CommonMiddleWindow}
    {S : PrintedSchedule L a} {k : Rank a}

abbrev EndpointSplitPayloadWord (k : Rank a) := PLift (k.1=0)×List Bool
abbrev EndpointSplitSlots (F : OrdinaryVertexPattern k) (B : Option (EndpointSplitPayloadWord k)) :=
  OrdinaryVertexSlot F ⊕ B.toFinset

def endpointSplitDemand (F : OrdinaryVertexPattern k) (B : Option (EndpointSplitPayloadWord k)) :
    EndpointSplitSlots F B→RawSplitDemand k
  | .inl (.inl (.inl i))=>.incoming i.1.1.1 i.1.1.2 i.1.2 (F.lowerValue i)
  | .inl (.inl (.inr i))=>.outgoing i.1.1.1 i.1.1.2.symm i.1.2 (F.upperValue i)
  | .inl (.inr i)=>.path i.1.1.down i.1.2
  | .inr e=>.payload e.1.1.down e.1.2

def endpointSplitRequest (U : CommonMiddleWindow) (l : Bool)
    (F : OrdinaryVertexPattern k) (B : Option (EndpointSplitPayloadWord k)) (x : EndpointSplitSlots F B) :
    ActualTypedSplitRequest U k (U.endpointOrdinarySplitReservoir l).role :=
  ⟨l,l,U.endpointOrdinarySplitReservoir l,rfl,endpointSplitDemand F B x⟩

theorem endpointSplitRequest_port_injective (U : CommonMiddleWindow) (l : Bool)
    (F : OrdinaryVertexPattern k) (B : Option (EndpointSplitPayloadWord k)) :
    Injective (fun x=>(U.endpointSplitRequest l F B x).port S) := by
  intro x y e
  rcases x with ((x | x) | x) | x <;> rcases y with ((y | y) | y) | y <;>
    simp only [endpointSplitRequest,endpointSplitDemand,ActualTypedSplitRequest.port,reduceCtorEq,
      PrintedMixedSplitPort.incoming.injEq,PrintedMixedSplitPort.outgoing.injEq] at e
  · have hq : x.1.1.1=y.1.1.1 := occurrencePredUnique x.1.1.2 y.1.1.2
    exact congrArg (fun t=>Sum.inl (Sum.inl (Sum.inl t)))
      (Subtype.ext (Prod.ext (Subtype.ext hq) e))
  · have hr : x.1.1.1=y.1.1.1 := Subtype.ext (x.1.1.2.symm.trans y.1.1.2)
    have E : (U.endpointOrdinarySplitReservoir l).upperPort S k x.1.1.1 x.1.1.2.symm x.1.2=
        (U.endpointOrdinarySplitReservoir l).upperPort S k x.1.1.1 x.1.1.2.symm y.1.2 := by
      have h (r t : Rank a) (ha : r.1=k.1+1) (hb : t.1=k.1+1) (i j : ℕ) (hh : r=t)
          (he : (U.endpointOrdinarySplitReservoir l).upperPort S k r ha i=
            (U.endpointOrdinarySplitReservoir l).upperPort S k t hb j) :
          (U.endpointOrdinarySplitReservoir l).upperPort S k r ha i=
            (U.endpointOrdinarySplitReservoir l).upperPort S k r ha j := by
        subst t
        exact he
      exact h _ _ _ _ _ _ hr e
    exact congrArg (fun t=>Sum.inl (Sum.inl (Sum.inr t)))
      (Subtype.ext (Prod.ext (Subtype.ext hr)
        (U.endpointOrdinarySplitReservoir_upperPort_inj S k _ _ l E)))
  · have e' : x=y := Subtype.ext (Option.some.inj
      ((Option.mem_toFinset.mp x.2).symm.trans (Option.mem_toFinset.mp y.2)))
    rw [e']
  · have e' : x=y := Subtype.ext (Option.some.inj
      ((Option.mem_toFinset.mp x.2).symm.trans (Option.mem_toFinset.mp y.2)))
    rw [e']

theorem endpointSplitRealizes_of_all_requests (U : CommonMiddleWindow) (S : PrintedSchedule L a) (k : Rank a)
    (A : ActualMasterBank U S k) (l : Bool) (p : (scheduleNode S k).physicalParent)
    (F : OrdinaryVertexPattern k) (B : Option (EndpointSplitPayloadWord k)) (N : ℕ)
    (all : ∀ (v : PrintedSplitRole) (p : (scheduleNode S k).physicalParent)
      (G : Finset (ActualTypedSplitRequest U k v)),
      Injective (fun t : G=>t.1.port S)→
      ∀ N,∃ n≥N,∀ t : G,A (t.1.site p n)∈t.1.openTest p n) :
    ∃ n≥N, let j := (U.endpointOrdinarySplitReservoir l).raw U S k p n
      U.OrdinaryVertexRealizes S k A l l F j ∧
        ∀ w : B.toFinset,A.readFields.payload k w.1.1.down (Quot.mk _ (l,l,j))∈printedFiniteWordCylinder w.1.2 := by
  let f := U.endpointSplitRequest l F B
  let G := Finset.univ.image f
  have hG : Injective (fun t : G=>t.1.port S) := by
    intro t w e
    obtain ⟨x,_,hx⟩ := Finset.mem_image.mp t.2
    obtain ⟨y,_,hy⟩ := Finset.mem_image.mp w.2
    have hxy : x=y := U.endpointSplitRequest_port_injective l F B
      ((congrArg (ActualTypedSplitRequest.port S) hx).trans
        (e.trans ((congrArg (ActualTypedSplitRequest.port S) hy).symm)))
    exact Subtype.ext (hx.symm.trans (hxy ▸ hy))
  obtain ⟨n,hn,h⟩ := all (U.endpointOrdinarySplitReservoir l).role p G hG N
  have h' (x : EndpointSplitSlots F B) : A ((f x).site p n)∈(f x).openTest p n :=
    h ⟨f x,Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩⟩
  refine ⟨n,hn,⟨fun j=>?_,fun j=>?_,fun j=>?_⟩,fun w=>?_⟩
  · exact h' (.inl (.inl (.inl j)))
  · exact h' (.inl (.inl (.inr j)))
  · rw [(U.endpointOrdinarySplitReservoir l).actualMaster_path_reads A p n j.1.1.down]
    exact h' (.inl (.inr j))
  · exact h' (.inr w)

end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.endpointSplitRealizes_of_all_requests
