import IUPrintedPairedReachableExecutionStock
import IUPrintedActualMasterOrdinaryScoreFamilyStock
import IUPrintedActualIndependentFirstVertexStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section

namespace CommonMiddleWindow
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a} {k : Rank a}
    {U : CommonMiddleWindow}

theorem printedRawExtraClassSlot_eq_endpointNewExtraRaw (r : Rank a) (hr : r.1=k.1+2)
    (l : Bool) (he : (U.endpointPair l).extra l=true)
    (w : (scheduleNode S r).physicalParent) (i : ℕ) :
    printedRawExtraClassSlot S (U.endpointPair l) k r hr l he w i=U.endpointNewExtraRaw S k r hr l he w i 0 := rfl

theorem picked_firstTwoSided
    (P : PairWindowSpec) {x : Bool→Diagram (printedDiagramSpec S)}
    {F : Bool→RawReindexing (printedDiagramSpec S)}
    {W : Bool→List (PrintedRawFiniteRead L S)} {A : Finset (PrintedRawPairSource (a:=a))}
    (B : PrintedActualChartFiniteState P S k x F W A)
    (hF : ∀ b r i,(F b).perm r i=i)
    (q : Rank a) (hq : q.1=k.1+1) (l : Bool) (i : ℕ) (hi : (⟨l,q,i⟩ : PrintedRawPairSource)∈A)
    (ht : (P.classDigitRaw S k q hq l i).1.1=.twoSided) :
    (P.classDigitRaw S k q hq l (B.pick l q i)).1.1=.twoSided := by
  have E := B.packet.first_read P S k q hq l (B.pick l q i)
  rw [B.picked_perm_eq hF l q i hi] at E
  exact (congrArg (fun j : FirstSuccessorChildDigit P.occurs (fun e=> !(P.privatePart e)) l => j.1.1) E).symm.trans ht

def extraRoleLower (q : Rank a) (hq : q.1=k.1+1) (l : Bool) (i : ℕ) :
    (scheduleNode S q).physicalParent×ℕ :=
  ((actualPairRankPosition S (U.endpointPair l) k q l i).1,
    ((U.endpointPair l).firstClassKey S k q hq l i).2.2)

theorem extraRoleLower_raw (q : Rank a) (hq : q.1=k.1+1) (l : Bool)
    (he : (U.endpointPair l).extra l=true) (i : ℕ)
    (ht : ((U.endpointPair l).classDigitRaw S k q hq l i).1.1=.twoSided) :
    U.endpointNewClassRaw S k q hq l (extraRoleLower (U:=U) (S:=S) q hq l i).1
      ⟨.twoSided,(U.endpointPair l).twoSided,rfl⟩ (extraRoleLower (U:=U) (S:=S) q hq l i).2=i := by
  apply (U.endpointPair l).firstClassKey_injective_of_singleton S k q hq l
    (((U.endpointPair l).extra_exact l).mp he).1
  rw [(U.endpointNewClassRaw_tracks S k q hq l _ _ _).2]
  exact Prod.ext rfl (Prod.ext ht.symm rfl)

theorem actual_master_newExtraClass_role (M : ActualMasterBank U S k) (l : Bool)
    {F : Bool→RawReindexing (printedDiagramSpec S)} {W : Bool→List (PrintedRawFiniteRead L S)}
    {A : Finset (PrintedRawPairSource (a:=a))}
    (B : PrintedActualChartFiniteState (U.endpointPair l) S k (M.adjacentDiagram l) F W A)
    (hF : ∀ b r i,(F b).perm r i=i)
    (q r : Rank a) (h : q.1+1=r.1) (hq : q.1=k.1+1) (hr : r.1=k.1+2)
    (he : (U.endpointPair l).extra l=true) (w : (scheduleNode S r).physicalParent)
    (all : ∀ (K : Finset ((scheduleNode S q).physicalParent×ℕ)) (bits : K→Bool),
      ∀ N,∃ n≥N,∀ z : K,M (extraClassLowerMasterSite q r h hq hr l he w n z.1)=bits z) :
    PrintedRoleTrialBase (S:=S) (P:=U.endpointPair l) (k:=k)
      (fun i : ℕ => i∉(B.packet.extraClasses l ((scheduleNode S r).physicalParentCode w)).domain)
      (fun i=>printedExtraClassFiniteLowerPort S (U.endpointPair l) k q r hq h l A (B.pick l)
        (printedRawExtraClassSlot S (U.endpointPair l) k r hr l he w i))
      (M.adjacentDiagram l) := by
  intro bits _ N
  let J := printedExtraClassFiniteLowerPorts S (U.endpointPair l) k q hq l A
  let pf (j : J) := B.pick l q j.1.index
  have hk (j : J) : (⟨l,q,j.1.index⟩ : PrintedRawPairSource)∈A := by
    have E := Finset.mem_filter.mp j.2
    have h : (⟨l,q,j.1.index⟩ : PrintedRawPairSource)=j.1 := by
      rcases j with ⟨⟨side,rank,index⟩,hj⟩
      have h' := Finset.mem_filter.mp hj
      have s : side=l := h'.2.1
      have rr : rank=q := h'.2.2.1
      cases s
      cases rr
      rfl
    rw [h]
    exact E.1
  have ht (j : J) : ((U.endpointPair l).classDigitRaw S k q hq l (pf j)).1.1=.twoSided :=
    picked_firstTwoSided (U.endpointPair l) B hF q hq l _ (hk j) (Finset.mem_filter.mp j.2).2.2.2
  let f (j : J) := extraRoleLower (U:=U) (S:=S) q hq l (pf j)
  have hf : Injective f := by
    intro i j e
    have ei := extraRoleLower_raw q hq l he (pf i) (ht i)
    have ej := extraRoleLower_raw q hq l he (pf j) (ht j)
    have e' : pf i=pf j := ei.symm.trans ((congrArg (fun w =>
      U.endpointNewClassRaw S k q hq l w.1 ⟨.twoSided,(U.endpointPair l).twoSided,rfl⟩ w.2) e).trans ej)
    have eq := B.pick_injOn_oldIndices l q ((PrintedActualChartFiniteState.mem_oldIndices l q _).2 (hk i))
      ((PrintedActualChartFiniteState.mem_oldIndices l q _).2 (hk j)) e'
    apply Subtype.ext
    rcases i with ⟨⟨b,qi,m⟩,hi⟩
    rcases j with ⟨⟨c,qj,n⟩,hj⟩
    exact (PrintedRawPairSource.mk.injEq _ _ _ _ _ _).mpr
      ⟨(Finset.mem_filter.mp hi).2.1.trans (Finset.mem_filter.mp hj).2.1.symm,
        (Finset.mem_filter.mp hi).2.2.1.trans (Finset.mem_filter.mp hj).2.2.1.symm,eq⟩
  let : Fintype J := by unfold J printedExtraClassFiniteLowerPorts; infer_instance
  let C := Finset.univ.image f
  have ref (u : C) : ∃ j : J, f j=u := by
    obtain ⟨j,_,e⟩ := Finset.mem_image.mp u.2
    exact ⟨j,e⟩
  let D := N∪(B.packet.extraClasses l ((scheduleNode S r).physicalParentCode w)).domain
  obtain ⟨n,hD,hBits⟩ := IndependentMatching.trialBeyondFinite (f:=id) injective_id D
    (fun n=>∀ u : C,M (extraClassLowerMasterSite q r h hq hr l he w n u.1)=bits (ref u).choose)
    (all C (fun u=>bits (ref u).choose))
  refine ⟨n,fun h=>hD (Finset.mem_union_right _ h),fun h=>hD (Finset.mem_union_left _ h),fun j=>?_⟩
  let u : C := ⟨f j,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩
  have E := (hBits u).trans (congrArg bits (hf (ref u).choose_spec))
  change occurrenceReadRaw (U.endpointPair l) S k (M.adjacentDiagram l)
    (.bit l q r h (printedRawExtraClassSlot S (U.endpointPair l) k r hr l he w n) (pf j))=_
  rw [printedRawExtraClassSlot_eq_endpointNewExtraRaw,M.adjacent_rawBit]
  change M (.bit q r h (Quot.mk _ (l,l,U.endpointNewExtraRaw S k r hr l he w n 0,pf j)))=_
  change M (.bit q r h (Quot.mk _ (l,l,U.endpointNewExtraRaw S k r hr l he w n 0,
    U.endpointNewClassRaw S k q hq l (f j).1 ⟨.twoSided,(U.endpointPair l).twoSided,rfl⟩ (f j).2)))=_ at E
  exact (congrArg (fun i=>M (.bit q r h (Quot.mk _
    (l,l,U.endpointNewExtraRaw S k r hr l he w n 0,i)))) (extraRoleLower_raw q hq l he (pf j) (ht j))).symm.trans E

end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.actual_master_newExtraClass_role


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
namespace CommonMiddleWindow
open IndependentMatching PrintedActualChartFiniteState
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a} {k : Rank a}
    {U : CommonMiddleWindow}

theorem adjacentMiddle_private (U : CommonMiddleWindow) (l : Bool) :
    (U.endpointPair l).privatePart (!l)=true := by
  cases l
  · exact U.leftMiddlePrivate
  · exact U.rightMiddlePrivate

theorem adjacentExtra_is_endpoint (l b : Bool) (h : (U.endpointPair l).extra b=true) : b=l := by
  by_contra hn
  have E : b=(!l) := by cases l <;> cases b <;> simp_all
  subst b
  exact Bool.noConfusion ((((U.endpointPair l).extra_exact (!l)).mp h).1.symm.trans (U.adjacentMiddle_private l))

theorem commonAdjacentReservoir_has_every_common (U : CommonMiddleWindow) (l b : Bool) (i : ℕ)
    (h : (U.endpointPair l).splitCommonRaw S k b i) :
    ∃ z : (scheduleNode S k).physicalParent×ℕ,
      (U.commonAdjacentReservoir l b).raw U S k z.1 z.2=i := by
  obtain ⟨n,hn⟩ := h
  let P := U.endpointPair l
  let p := (actualPairRankPosition S P k k b i).1
  let j := (U.commonAdjacentReservoir l b).raw U S k p n
  have hR := commonAdjacentReservoir_position (U:=U) (S:=S) l b p n
  refine ⟨(p,n),(actualPairRankPosition S P k k b).injective (Prod.ext hR.1 ?_)⟩
  let exp := Equiv.cast (congrArg PairChildSpec.Digit
    (show P.childAt k k b=.split (P.privatePart b) by simp [PairWindowSpec.childAt]))
  apply exp.injective
  exact Subtype.ext (hR.2.trans hn.symm)

theorem firstClass_read_common_same (M : ActualMasterBank U S k) (l b : Bool)
    (r : Rank a) (hr : r.1=k.1+1) (i j c : ℕ)
    (hC : (U.endpointPair l).splitCommonRaw S k b c)
    (he : (U.endpointPair l).firstClassKey S k r hr b i=(U.endpointPair l).firstClassKey S k r hr b j) :
    occurrenceReadRaw (U.endpointPair l) S k (M.adjacentDiagram l) (.bit b k r hr.symm i c)=
    occurrenceReadRaw (U.endpointPair l) S k (M.adjacentDiagram l) (.bit b k r hr.symm j c) := by
  let P := U.endpointPair l
  have H : P.bitOwner S k k r (printedPairEdgeMode k k r hr.symm) b i c=
      P.bitOwner S k k r (printedPairEdgeMode k k r hr.symm) b j c := by
    change P.splitCommonRaw S k b c at hC
    change P.firstClassKey S k r hr b i=P.firstClassKey S k r hr b j at he
    simp [printedPairEdgeMode,hr,PairWindowSpec.bitOwner,hC,he]
  have e : P.occurrenceOwner S k (.bit b k r hr.symm i c)=P.occurrenceOwner S k (.bit b k r hr.symm j c) :=
    congrArg (PrintedPairOwner.bit r) H
  exact (P.rawPairCompatible_of_chart S k (actualAmalgamAdjacent M.readFields.actualAmalgam l)) _ _ e

theorem actual_master_middle_newFirstClass_role (M : ActualMasterBank U S k) (l : Bool)
    {F : Bool→RawReindexing (printedDiagramSpec S)} {W : Bool→List (PrintedRawFiniteRead L S)}
    {A : Finset (PrintedRawPairSource (a:=a))}
    (B : PrintedActualChartFiniteState (U.endpointPair l) S k (M.adjacentDiagram l) F W A)
    (hF : ∀ b r i,(F b).perm r i=i)
    (r : Rank a) (hr : r.1=k.1+1)
    (w : (scheduleNode S r).physicalParent) (K : ActiveClassKind (U.endpointPair l).occurs (!l))
    (all : ∀ (G : Finset ((scheduleNode S k).physicalParent×ℕ)) (bits : G→Bool),
      ∀ N,∃ n≥N,∀ z : G,M (middleNewClassLowerSite r hr l w K n z.1)=bits z) :
    PrintedRoleTrialBase (S:=S) (P:=U.endpointPair l) (k:=k)
      (fun i : ℕ => i∉(B.packet.firstClasses ((scheduleNode S r).physicalParentCode w) K.1).domain)
      (fun i=>printedFirstClassPort S (U.endpointPair l) k r hr.symm (!l) A (B.pick (!l))
        (printedRawFirstClassSlot S (U.endpointPair l) k r hr (!l) w K i))
      (M.adjacentDiagram l) := by
  intro bits _ N
  let P := U.endpointPair l
  let J : Type (u+1) := ↥(A.filter fun d=>d.side=(!l) ∧ d.rank=k ∧ P.splitCommonRaw S k (!l) d.index)
  have hOld (j : J) : (⟨!l,k,j.1.index⟩ : PrintedRawPairSource)∈A := by
    rcases j with ⟨⟨s,q,i⟩,hj⟩
    have E := Finset.mem_filter.mp hj
    have es : s=(!l) := E.2.1
    have er : q=k := E.2.2.1
    subst s q
    exact E.1
  have hCommon (j : J) : P.splitCommonRaw S k (!l) (B.pick (!l) k j.1.index) := by
    apply (B.packet.splitCommon_iff P S k (!l) _).mp
    rw [B.picked_perm_eq hF _ _ _ (hOld j)]
    exact (Finset.mem_filter.mp j.2).2.2.2
  have hRaw (j : J) :
      ∃ z : (scheduleNode S k).physicalParent×ℕ,
        U.rawMiddleCommonSplit S k l z.1 z.2=B.pick (!l) k j.1.index := by
    obtain ⟨z,he⟩ := U.commonAdjacentReservoir_has_every_common l (!l) _ (hCommon j)
    exact ⟨z,by cases l <;> exact he⟩
  let f (j : J) := (hRaw j).choose
  have hf : Injective f := by
    intro i j e
    have E := ((hRaw i).choose_spec).symm.trans
      ((congrArg (fun z=>U.rawMiddleCommonSplit S k l z.1 z.2) e).trans ((hRaw j).choose_spec))
    have eq := B.pick_injOn_oldIndices (!l) k ((mem_oldIndices (!l) k _).2 (hOld i))
      ((mem_oldIndices (!l) k _).2 (hOld j)) E
    apply Subtype.ext
    rcases i with ⟨⟨b,qi,m⟩,hi⟩
    rcases j with ⟨⟨c,qj,n⟩,hj⟩
    exact (PrintedRawPairSource.mk.injEq _ _ _ _ _ _).mpr
      ⟨(Finset.mem_filter.mp hi).2.1.trans (Finset.mem_filter.mp hj).2.1.symm,
        (Finset.mem_filter.mp hi).2.2.1.trans (Finset.mem_filter.mp hj).2.2.1.symm,eq⟩
  let : Fintype J := by unfold J; infer_instance
  let C := Finset.univ.image f
  have ref (u : C) : ∃ j : J,f j=u := by
    obtain ⟨j,_,e⟩ := Finset.mem_image.mp u.2
    exact ⟨j,e⟩
  let v (j : J) := bits (Sum.inl j)
  let D := N∪(B.packet.firstClasses ((scheduleNode S r).physicalParentCode w) K.1).domain
  obtain ⟨n,hD,hBits⟩ := trialBeyondFinite (f:=id) injective_id D
    (fun n=>∀ u : C,M (middleNewClassLowerSite r hr l w K n u.1)=v (ref u).choose)
    (all C (fun u=>v (ref u).choose))
  refine ⟨n,fun h=>hD (Finset.mem_union_right _ h),fun h=>hD (Finset.mem_union_left _ h),fun j=>?_⟩
  rcases j with j|j
  · let u : C := ⟨f j,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩
    have E := (hBits u).trans (congrArg v (hf (ref u).choose_spec))
    let i := printedRawFirstClassSlot S P k r hr (!l) w K n
    let i' := U.middleNewClassRaw S k r hr l w K n
    let c := B.pick (!l) k j.1.index
    have Ekey : P.firstClassKey S k r hr (!l) i=P.firstClassKey S k r hr (!l) i' :=
      (printedRawFirstClassSlot_class S P k r hr (!l) w K n).trans
        (U.middleNewClassRaw_tracks S k r hr l w K n).2.symm
    refine (firstClass_read_common_same M l (!l) r hr i i' c (hCommon j) Ekey).trans ?_
    rw [M.adjacent_rawBit]
    change M (.bit k r hr.symm (Quot.mk _ (l,!l,i',c)))=_
    change M (.bit k r hr.symm (Quot.mk _ (l,!l,i',U.rawMiddleCommonSplit S k l (f j).1 (f j).2)))=_ at E
    exact (congrArg (fun c=>M (.bit k r hr.symm (Quot.mk _ (l,!l,i',c)))) ((hRaw j).choose_spec)).symm.trans E
  · have h : (!(P.privatePart (!l)))=true := (Finset.mem_filter.mp j.2).2.2.2
    have he := U.adjacentMiddle_private l
    simp [P,he] at h

end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.actual_master_middle_newFirstClass_role




namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
namespace CommonMiddleWindow
open IndependentMatching PrintedActualChartFiniteState
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a} {k : Rank a}
    {U : CommonMiddleWindow} {l : Bool}

theorem printedRawFirstClassSlot_eq_endpointNewClassRaw
    (r : Rank a) (hr : r.1=k.1+1) (p : (scheduleNode S r).physicalParent)
    (K : ActiveClassKind (U.endpointPair l).occurs l) (i : ℕ)
    (hs : (U.endpointPair l).privatePart l=false) :
    printedRawFirstClassSlot S (U.endpointPair l) k r hr l p K i=U.endpointNewClassRaw S k r hr l p K i := by
  apply (U.endpointPair l).firstClassKey_injective_of_singleton S k r hr l hs
  exact (printedRawFirstClassSlot_class S (U.endpointPair l) k r hr l p K i).trans
    (U.endpointNewClassRaw_tracks S k r hr l p K i).2.symm

def EndpointNewClassTrialPort.asBit (r : Rank a) (hr : r.1=k.1+1)
    (p : (scheduleNode S r).physicalParent) (K : ActiveClassKind (U.endpointPair l).occurs l) (n : ℕ) :
    EndpointNewClassTrialPort U S k l→PrintedChartBitPort a
  | .lower a m=>⟨l,k,r,hr.symm,
    U.endpointNewClassRaw S k r hr l p K n,U.rawEndpointCommonSplit S k l a m⟩
  | .privateLower a m he=>⟨l,k,r,hr.symm,
    U.endpointNewClassRaw S k r hr l p K n,U.rawEndpointPrivateSplit S k l he a m⟩
  | .plainUpper t ht _ j=>⟨l,r,t,windowSecond_edge k r t hr ht,j,U.endpointNewClassRaw S k r hr l p K n⟩
  | .extraUpper t ht he a c m=>⟨l,r,t,windowSecond_edge k r t hr ht,
    (U.endpointExtraPosition S k t ht l he).symm (a,c,m),U.endpointNewClassRaw S k r hr l p K n⟩

theorem EndpointNewClassTrialPort.read_asBit (M : ActualMasterBank U S k)
    (r : Rank a) (hr : r.1=k.1+1) (p : (scheduleNode S r).physicalParent)
    (K : ActiveClassKind (U.endpointPair l).occurs l) (n : ℕ) (t : EndpointNewClassTrialPort U S k l) :
    t.read r hr p K n M=(t.asBit r hr p K n).value S (U.endpointPair l) k (M.adjacentDiagram l) := by
  cases t <;>
    simp only [asBit,PrintedChartBitPort.value] <;> exact (M.adjacent_rawBit _ _ _ _ _ _ _).symm

theorem EndpointNewClassTrialPort.asBit_owner_of_same_name
    (r : Rank a) (hr : r.1=k.1+1) (p : (scheduleNode S r).physicalParent)
    (K : ActiveClassKind (U.endpointPair l).occurs l) (n : ℕ)
    (x y : EndpointNewClassTrialPort U S k l) (eq : x.name r p K n=y.name r p K n) :
    (x.asBit r hr p K n).owner S (U.endpointPair l) k=
      (y.asBit r hr p K n).owner S (U.endpointPair l) k := by
  by_cases hk : (U.endpointPair l).extra l=true→K.1≠.twoSided
  · exact congrArg (fun z : EndpointNewClassTrialPort U S k l =>
      (z.asBit r hr p K n).owner S (U.endpointPair l) k)
      (EndpointNewClassTrialPort.name_injective r p K n hk eq)
  push Not at hk
  obtain ⟨hE,hK⟩ := hk
  have hV : ((U.endpointPair l).classDigitRaw S k r hr l (U.endpointNewClassRaw S k r hr l p K n)).1.1=.twoSided :=
    (congrArg (fun t : PrintedFirstClassKey=>t.2.1) (U.endpointNewClassRaw_tracks S k r hr l p K n).2).trans hK
  cases x <;> cases y <;>
    simp [EndpointNewClassTrialPort.name,PrintedThreeTowerBit.upperEndpoint,hK] at eq
  · obtain ⟨h₁,h₂⟩ := eq
    subst_vars
    rfl
  · obtain ⟨h₁,h₂⟩ := eq
    subst_vars
    rfl
  · rename_i t ht hp j t' ht' hp' j'
    simp [hE] at hp
  · rename_i t ht he a c m t' ht' he' a' c' m'
    have hT : t=t' := Subtype.ext (ht.trans ht'.symm)
    subst t'
    obtain ⟨hd,hc⟩ := eq
    have hD : a=a' := (scheduleNode S t).physicalParentCode.injective hd
    cases hD
    cases hc
    let j := (U.endpointExtraPosition S k t ht l he).symm (a,c,m)
    let j' := (U.endpointExtraPosition S k t ht l he).symm (a,c,m')
    have hj : (U.endpointPair l).extraClassKey S k t ht l he j=
        (U.endpointPair l).extraClassKey S k t ht l he j' := by
      have E := U.endpointExtraPosition_key_member S k t ht l he j
      have E' := U.endpointExtraPosition_key_member S k t ht l he j'
      dsimp only at E E'
      have H := (U.endpointExtraPosition S k t ht l he).apply_symm_apply (a,c,m)
      have H' := (U.endpointExtraPosition S k t ht l he).apply_symm_apply (a,c,m')
      change (U.endpointExtraPosition S k t ht l he) j=(a,c,m) at H
      change (U.endpointExtraPosition S k t ht l he) j'=(a,c,m') at H'
      rw [H] at E
      rw [H'] at E'
      exact (congrArg Prod.fst E).trans (congrArg Prod.fst E').symm
    set i := U.endpointNewClassRaw S k r hr l p K n
    change (U.endpointPair l).occurrenceOwner S k (.bit l r t (windowSecond_edge k r t hr ht) j i)=
      (U.endpointPair l).occurrenceOwner S k (.bit l r t (windowSecond_edge k r t hr ht) j' i)
    simp [PairWindowSpec.occurrenceOwner,printedPairEdgeMode,ht,PairWindowSpec.bitOwner,he,hV,hj]

end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.EndpointNewClassTrialPort.asBit_owner_of_same_name

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
namespace CommonMiddleWindow
open IndependentMatching PrintedActualChartFiniteState
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a} {k : Rank a}
    {U : CommonMiddleWindow} {l : Bool}

theorem endpointFirstUpperPort_asBit (r t : Rank a) (hr : r.1=k.1+1) (ht : t.1=k.1+2)
    (w : (scheduleNode S r).physicalParent) (K : ActiveClassKind (U.endpointPair l).occurs l) (n j : ℕ) :
    (endpointFirstUpperPort (U:=U) (S:=S) (l:=l) t ht j).asBit r hr w K n =
      ⟨l,r,t,windowSecond_edge k r t hr ht,j,U.endpointNewClassRaw S k r hr l w K n⟩ := by
  unfold endpointFirstUpperPort
  split
  · rename_i he
    change (⟨l,r,t,windowSecond_edge k r t hr ht,
      (U.endpointExtraPosition S k t ht l he).symm
        (((U.endpointExtraPosition S k t ht l he) j).1,((U.endpointExtraPosition S k t ht l he) j).2.1,
          ((U.endpointExtraPosition S k t ht l he) j).2.2),U.endpointNewClassRaw S k r hr l w K n⟩ :
      PrintedChartBitPort a)=_
    exact congrArg (fun j=>(⟨l,r,t,windowSecond_edge k r t hr ht,j,U.endpointNewClassRaw S k r hr l w K n⟩ :
      PrintedChartBitPort a)) (Equiv.symm_apply_apply _ _)
  · rfl

theorem actual_master_endpoint_newFirstClass_role (M : ActualMasterBank U S k) (l : Bool)
    {F : Bool→RawReindexing (printedDiagramSpec S)} {W : Bool→List (PrintedRawFiniteRead L S)}
    {A : Finset (PrintedRawPairSource (a:=a))}
    (B : PrintedActualChartFiniteState (U.endpointPair l) S k (M.adjacentDiagram l) F W A)
    (hF : ∀ b r i,(F b).perm r i=i)
    (r : Rank a) (hr : r.1=k.1+1)
    (w : (scheduleNode S r).physicalParent) (K : ActiveClassKind (U.endpointPair l).occurs l)
    (all : ∀ (G : Finset (EndpointNewClassTrialPort U S k l)),
      Injective (fun t : G=>t.1.name r w K 0)→∀ bits : G→Bool,
      ∀ N,∃ n≥N,∀ t : G,t.1.read r hr w K n M=bits t) :
    PrintedRoleTrialBase (S:=S) (P:=U.endpointPair l) (k:=k)
      (fun i : ℕ => i∉(B.packet.firstClasses ((scheduleNode S r).physicalParentCode w) K.1).domain)
      (fun i=>printedFirstClassPort S (U.endpointPair l) k r hr.symm l A (B.pick l)
        (printedRawFirstClassSlot S (U.endpointPair l) k r hr l w K i))
      (M.adjacentDiagram l) := by
  intro bits hCons N
  let P := U.endpointPair l
  let J₀ : Type (u+1) := ↥(A.filter fun d=>d.side=l ∧ d.rank=k ∧ P.splitCommonRaw S k l d.index)
  let J₁ : Type (u+1) := ↥(A.filter fun d=>d.side=l ∧ r.1+1=d.rank.1 ∧ (!(P.privatePart l))=true)
  let J := printedFirstClassPorts S P k r l A
  let port (n : ℕ) := printedFirstClassPort S P k r hr.symm l A (B.pick l) (printedRawFirstClassSlot S P k r hr l w K n)
  have hOld (j : J₀) : (⟨l,k,j.1.index⟩ : PrintedRawPairSource)∈A := by
    rcases j with ⟨⟨s,q,i⟩,hj⟩
    have E := Finset.mem_filter.mp hj
    have es : s=l := E.2.1
    have er : q=k := E.2.2.1
    subst s q
    exact E.1
  have hCommon (j : J₀) : P.splitCommonRaw S k l (B.pick l k j.1.index) := by
    apply (B.packet.splitCommon_iff P S k l _).mp
    rw [B.picked_perm_eq hF _ _ _ (hOld j)]
    exact (Finset.mem_filter.mp j.2).2.2.2
  have hRaw (j : J₀) :
      ∃ z : (scheduleNode S k).physicalParent×ℕ,
        U.rawEndpointCommonSplit S k l z.1 z.2=B.pick l k j.1.index := by
    obtain ⟨z,he⟩ := U.commonAdjacentReservoir_has_every_common l l _ (hCommon j)
    exact ⟨z,by cases l <;> exact he⟩
  have hRank (j : J₁) : j.1.rank.1=k.1+2 := by
    rw [←one_add_one_eq_two,←add_assoc,←hr]
    exact (Finset.mem_filter.mp j.2).2.2.1.symm
  let f : J→EndpointNewClassTrialPort U S k l := fun j => match j with
    | .inl x=>.lower (hRaw x).choose.1 (hRaw x).choose.2
    | .inr x=>endpointFirstUpperPort x.1.rank (hRank x) (B.pick l x.1.rank x.1.index)
  have hOwn (n : ℕ) (j : J) : ((f j).asBit r hr w K n).owner S P k=(port n j).owner S P k := by
    rcases j with j|j
    · have E := (hRaw j).choose_spec
      change (P.occurrenceOwner S k (.bit l k r hr.symm (U.endpointNewClassRaw S k r hr l w K n)
        (U.rawEndpointCommonSplit S k l (hRaw j).choose.1 (hRaw j).choose.2)))=_
      rw [E]
      let y := B.pick l k j.1.index
      have hKind : P.firstClassKey S k r hr l (U.endpointNewClassRaw S k r hr l w K n)=
        P.firstClassKey S k r hr l (printedRawFirstClassSlot S P k r hr l w K n) :=
        (U.endpointNewClassRaw_tracks S k r hr l w K n).2.trans (printedRawFirstClassSlot_class S P k r hr l w K n).symm
      change P.occurrenceOwner S k (.bit l k r hr.symm (U.endpointNewClassRaw S k r hr l w K n) y)=
        P.occurrenceOwner S k (.bit l k r hr.symm (printedRawFirstClassSlot S P k r hr l w K n) y)
      have hy : P.splitCommonRaw S k l y := hCommon j
      simp [PairWindowSpec.occurrenceOwner,printedPairEdgeMode,hr,PairWindowSpec.bitOwner,hy,hKind]
    · have hs : P.privatePart l=false := by
        simpa using (Finset.mem_filter.mp j.2).2.2.2
      change ((endpointFirstUpperPort j.1.rank (hRank j) (B.pick l j.1.rank j.1.index)).asBit r hr w K n).owner S P k=_
      rw [endpointFirstUpperPort_asBit,←printedRawFirstClassSlot_eq_endpointNewClassRaw r hr w K n hs]
      rfl
  let D := (B.packet.firstClasses ((scheduleNode S r).physicalParentCode w) K.1).domain
  obtain ⟨i,hi,_⟩ := trialBeyondFinite (f:=id) injective_id D (fun _=>True) (fun n=>⟨n,le_rfl,trivial⟩)
  have hKey (a b : J) (e : (f a).name r w K 0=(f b).name r w K 0) : bits a=bits b := by
    have E : (f a).name r w K i=(f b).name r w K i := by
      simpa only [EndpointNewClassTrialPort.resetName] using congrArg (resetEndpointTrialNumber i) e
    exact hCons i hi _ _ ((hOwn i a).symm.trans
      ((EndpointNewClassTrialPort.asBit_owner_of_same_name r hr w K i _ _ E).trans (hOwn i b)))
  let : Fintype J := by unfold J printedFirstClassPorts; infer_instance
  let C := Finset.univ.image (fun j : J=>(f j).name r w K 0)
  have choose (u : C) : ∃ j : J,(f j).name r w K 0=u := by
    obtain ⟨j,_,e⟩ := Finset.mem_image.mp u.2
    exact ⟨j,e⟩
  let repr (u : C) := f (choose u).choose
  let G := Finset.univ.image repr
  have ref (g : G) : ∃ u : C,repr u=g := by
    obtain ⟨u,_,e⟩ := Finset.mem_image.mp g.2
    exact ⟨u,e⟩
  have hG : Injective (fun g : G=>g.1.name r w K 0) := by
    intro g g' eq
    have a := (ref g).choose_spec
    have b := (ref g').choose_spec
    have c : (ref g).choose=(ref g').choose := by
      apply Subtype.ext
      exact ((choose (ref g).choose).choose_spec).symm.trans
        ((congrArg (EndpointNewClassTrialPort.name r w K 0) a).trans
          (eq.trans ((congrArg (EndpointNewClassTrialPort.name r w K 0) b).symm.trans
            (choose (ref g').choose).choose_spec)))
    exact Subtype.ext (a.symm.trans (c ▸ b))
  obtain ⟨n,hn,h⟩ := trialBeyondFinite (f:=id) injective_id (N∪D)
    (fun n=>∀ g : G,g.1.read r hr w K n M=bits (choose (ref g).choose).choose)
    (all G hG (fun g=>bits (choose (ref g).choose).choose))
  refine ⟨n,fun h=>hn (Finset.mem_union_right _ h),fun h=>hn (Finset.mem_union_left _ h),fun j=>?_⟩
  let c : C := ⟨(f j).name r w K 0,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩
  let g : G := ⟨repr c,Finset.mem_image.mpr ⟨c,Finset.mem_univ _,rfl⟩⟩
  let j' := (choose (ref g).choose).choose
  have E : (f j').name r w K 0=(f j).name r w K 0 :=
    (congrArg (EndpointNewClassTrialPort.name r w K 0) (ref g).choose_spec).trans (choose c).choose_spec
  have E' : (f j').name r w K n=(f j).name r w K n := by
    simpa only [EndpointNewClassTrialPort.resetName] using congrArg (resetEndpointTrialNumber n) E
  have he : f j'=g.1 := (ref g).choose_spec
  have H : (f j').read r hr w K n M=bits j := calc
    _ = g.1.read r hr w K n M := congrArg (fun p=>p.read r hr w K n M) he
    _ = bits j' := h g
    _ = bits j := hKey j' j E
  have H' : ((f j').asBit r hr w K n).value S P k (M.adjacentDiagram l)=bits j :=
    ((f j').read_asBit M r hr w K n).symm.trans H
  have hEqu := (hOwn n j).symm.trans
    ((EndpointNewClassTrialPort.asBit_owner_of_same_name r hr w K n _ _ E').symm)
  have read_eq (v w : PrintedChartBitPort a) (h : v.owner S P k=w.owner S P k) :
      v.value S P k (M.adjacentDiagram l)=w.value S P k (M.adjacentDiagram l) :=
    P.rawPairCompatible_of_chart S k (actualAmalgamAdjacent M.readFields.actualAmalgam l) v.occurrence w.occurrence h
  exact (read_eq _ _ hEqu).trans H'

end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.actual_master_endpoint_newFirstClass_role




namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
namespace CommonMiddleWindow
open IndependentMatching PrintedActualChartFiniteState
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a} {k : Rank a}
    {U : CommonMiddleWindow}

theorem finite_member_trial_from_bank {P : PairWindowSpec}
    {x : Bool→Diagram (printedDiagramSpec S)} {J D : Type (u+1)}
    [Fintype J] (G : Finset ℕ) (port : ℕ→J→PrintedChartBitPort a)
    (f : J→D) (hf : Injective f) (read : ℕ→D→Bool)
    (hread : ∀ n j, (port n j).value S P k x=read n (f j))
    (all : ∀ (T : Finset D) (_ : ∀ d : T, ∃ j, f j=d) (bits : T→Bool),
      ∀ N,∃ n≥N,∀ d : T,read n d=bits d) :
    PrintedRoleTrialBase (S:=S) (P:=P) (k:=k) (· ∉ G) port x := by
  intro bits _ N
  let T := Finset.univ.image f
  have repr (d : T) : ∃ j, f j=d := by
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp d.2
    exact ⟨j,hj⟩
  obtain ⟨n,hn,h⟩ := trialBeyondFinite (f:=id) injective_id (N∪G)
    (fun n=>∀ d : T,read n d=bits (repr d).choose) (all T repr _)
  refine ⟨n,fun hn' =>hn (Finset.mem_union_right _ hn'),
    fun hn'=>hn (Finset.mem_union_left _ hn'),fun j=>?_⟩
  let d : T := ⟨f j,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩
  exact (hread n j).trans ((h d).trans (congrArg bits (hf (repr d).choose_spec)))

theorem memberPorts_rawAnchor {q : Rank a} {l : Bool} {free : ℕ→Prop}
    {A : Finset (PrintedRawPairSource (a:=a))}
    (j : ↥(A.filter fun d=>d.side=l ∧ d.rank=q ∧ free d.index)) :
    (⟨l,q,j.1.index⟩ : PrintedRawPairSource)∈A := by
  rcases j with ⟨⟨b,s,m⟩,hj⟩
  obtain ⟨hA,hb,hs,_⟩ := Finset.mem_filter.mp hj
  dsimp only at hb hs ⊢
  subst b s
  exact hA

theorem memberPorts_lowerFree {q : Rank a} {l : Bool} {free : ℕ→Prop}
    {A : Finset (PrintedRawPairSource (a:=a))}
    (j : ↥(A.filter fun d=>d.side=l ∧ d.rank=q ∧ free d.index)) : free j.1.index :=
  (Finset.mem_filter.mp j.2).2.2.2

theorem memberPorts_lower_eq {q : Rank a} {l : Bool} {free : ℕ→Prop}
    {A : Finset (PrintedRawPairSource (a:=a))}
    (i j : ↥(A.filter fun d=>d.side=l ∧ d.rank=q ∧ free d.index))
    (e : i.1.index=j.1.index) : i=j := by
  apply Subtype.ext
  exact (PrintedRawPairSource.mk.injEq _ _ _ _ _ _).mpr
    ⟨(Finset.mem_filter.mp i.2).2.1.trans (Finset.mem_filter.mp j.2).2.1.symm,
     (Finset.mem_filter.mp i.2).2.2.1.trans (Finset.mem_filter.mp j.2).2.2.1.symm,e⟩

theorem memberPorts_rawAnchor_upper {r : Rank a} {l : Bool}
    {A : Finset (PrintedRawPairSource (a:=a))}
    (j : ↥(A.filter fun d=>d.side=l ∧ r.1+1=d.rank.1)) :
    (⟨l,j.1.rank,j.1.index⟩ : PrintedRawPairSource)∈A := by
  rcases j with ⟨⟨b,s,m⟩,hj⟩
  obtain ⟨hA,hb,_⟩ := Finset.mem_filter.mp hj
  dsimp only at hb ⊢
  subst b
  exact hA

theorem picked_firstKind
    (P : PairWindowSpec) {x : Bool→Diagram (printedDiagramSpec S)}
    {F : Bool→RawReindexing (printedDiagramSpec S)}
    {W : Bool→List (PrintedRawFiniteRead L S)} {A : Finset (PrintedRawPairSource (a:=a))}
    (B : PrintedActualChartFiniteState P S k x F W A)
    (hF : ∀ b r i,(F b).perm r i=i)
    (q : Rank a) (hq : q.1=k.1+1) (l : Bool) (i : ℕ) (hi : (⟨l,q,i⟩ : PrintedRawPairSource)∈A) :
    (P.classDigitRaw S k q hq l (B.pick l q i)).1.1=(P.classDigitRaw S k q hq l i).1.1 := by
  have E := B.packet.first_read P S k q hq l (B.pick l q i)
  rw [B.picked_perm_eq hF l q i hi] at E
  exact (congrArg (fun j : FirstSuccessorChildDigit P.occurs (fun e=> !(P.privatePart e)) l => j.1.1) E).symm

theorem actual_master_existingExtraMember_role (M : ActualMasterBank U S k) (l : Bool)
    {F : Bool→RawReindexing (printedDiagramSpec S)} {W : Bool→List (PrintedRawFiniteRead L S)}
    {A : Finset (PrintedRawPairSource (a:=a))}
    (B : PrintedActualChartFiniteState (U.endpointPair l) S k (M.adjacentDiagram l) F W A)
    (hF : ∀ b r i,(F b).perm r i=i)
    (q r : Rank a) (h : q.1+1=r.1) (hq : q.1=k.1+1) (hr : r.1=k.1+2)
    (he : (U.endpointPair l).extra l=true) (w : (scheduleNode S r).physicalParent) (c : ℕ)
    (all : ∀ (T : Finset (ExtraVertexTrialPort U S q r l)) (bits : T→Bool),
      (∀ z : T,z.1.privateEnough)→∀ N,
        ∃ n≥N,∀ z : T,z.1.read hq hr he w c n M=bits z) :
    PrintedRoleTrialBase (S:=S) (P:=U.endpointPair l) (k:=k)
      (fun i : ℕ => i∉(B.packet.extraMembers l ((scheduleNode S r).physicalParentCode w) c).domain)
      (fun i=>printedMemberFreePort q r h l
        (fun j=>((U.endpointPair l).classDigitRaw S k q hq l j).1.1≠.twoSided)
        A (B.pick l) (printedRawExtraMemberSlot S (U.endpointPair l) k r hr l he w c i))
      (M.adjacentDiagram l) := by
  let P := U.endpointPair l
  let free (j : ℕ) := (P.classDigitRaw S k q hq l j).1.1≠.twoSided
  let J := printedMemberFreePorts q r l free A
  let : Fintype J := by unfold J printedMemberFreePorts; infer_instance
  let pos i := U.endpointSuccessorPosition S k q hq l (B.pick l q i)
  let f : J→ExtraVertexTrialPort U S q r l
    | .inl d=>.lower (pos d.1.index).1 (pos d.1.index).2
    | .inr d=>.upper d.1.rank (Finset.mem_filter.mp d.2).2.2 (B.pick l d.1.rank d.1.index)
  have hfree (j : J) : (f j).privateEnough := by
    cases j with
    | inl d =>
      change (pos d.1.index).2.1.1≠.twoSided
      simp only [pos,endpointSuccessorPosition_raw]
      rw [picked_firstKind (U.endpointPair l) B hF q hq l _ (memberPorts_rawAnchor d)]
      exact memberPorts_lowerFree d
    | inr _ => trivial
  have hf : Injective f := by
    intro i j e
    cases i with
    | inl i =>
      cases j with
      | inr j => cases e
      | inl j =>
        have ev : pos i.1.index=pos j.1.index := by
          simpa only [f,ExtraVertexTrialPort.lower.injEq,Prod.ext_iff] using e
        have ei := (U.endpointSuccessorPosition S k q hq l).injective ev
        have eq := B.pick_injOn_oldIndices l q ((PrintedActualChartFiniteState.mem_oldIndices l q _).2 (memberPorts_rawAnchor i))
          ((PrintedActualChartFiniteState.mem_oldIndices l q _).2 (memberPorts_rawAnchor j)) ei
        apply congrArg Sum.inl
        exact memberPorts_lower_eq i j eq
    | inr i =>
      cases j with
      | inl j => cases e
      | inr j =>
        have H : i.1.rank=j.1.rank ∧ B.pick l i.1.rank i.1.index=B.pick l j.1.rank j.1.index := by
          simpa only [f,ExtraVertexTrialPort.upper.injEq] using e
        have eq := B.pick_injOn_oldIndices l i.1.rank
          ((PrintedActualChartFiniteState.mem_oldIndices l i.1.rank _).2 (memberPorts_rawAnchor_upper i))
          ((PrintedActualChartFiniteState.mem_oldIndices l i.1.rank _).2 (by simpa only [H.1] using memberPorts_rawAnchor_upper j))
          (by simpa only [H.1] using H.2)
        apply congrArg Sum.inr
        apply Subtype.ext
        exact (PrintedRawPairSource.mk.injEq _ _ _ _ _ _).mpr
          ⟨(Finset.mem_filter.mp i.2).2.1.trans (Finset.mem_filter.mp j.2).2.1.symm,H.1,eq⟩
  have E (i : ℕ) :
      printedRawExtraMemberSlot S P k r hr l he w c i=U.endpointNewExtraRaw S k r hr l he w c i := by
    rfl
  refine finite_member_trial_from_bank _ _ f hf (fun n d=>d.read hq hr he w c n M) ?_ ?_
  · intro n j
    cases j with
    | inl d =>
      change occurrenceReadRaw P S k (M.adjacentDiagram l)
        (.bit l q r h (printedRawExtraMemberSlot S P k r hr l he w c n) (B.pick l q d.1.index))=_
      rw [E,M.adjacent_rawBit]
      change M (.bit q r h (Quot.mk _ (l,l,U.endpointNewExtraRaw S k r hr l he w c n,B.pick l q d.1.index))) =
        M (.bit q r h (Quot.mk _ (l,l,U.endpointNewExtraRaw S k r hr l he w c n,
          (U.endpointSuccessorPosition S k q hq l).symm (pos d.1.index))))
      rw [Equiv.symm_apply_apply]
    | inr d =>
      let ht := (Finset.mem_filter.mp d.2).2.2
      change occurrenceReadRaw P S k (M.adjacentDiagram l)
        (.bit l r d.1.rank ht (B.pick l d.1.rank d.1.index) (printedRawExtraMemberSlot S P k r hr l he w c n))=_
      rw [E,M.adjacent_rawBit]
      rfl
  · intro T hfT bits N
    exact all T bits (fun d=> (hfT d).choose_spec ▸ hfree (hfT d).choose) N

end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.actual_master_existingExtraMember_role




namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
namespace CommonMiddleWindow
open IndependentMatching PrintedActualChartFiniteState
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a} {k : Rank a}
    {U : CommonMiddleWindow}

abbrev printedMemberPortLower {a : Ordinal.{u}} (q : Rank a) (l : Bool) (free : ℕ→Prop)
    (A : Finset (PrintedRawPairSource (a:=a))) : Type (u+1) :=
  ↥(A.filter fun d=>d.side=l ∧ d.rank=q ∧ free d.index)

theorem picked_splitCommon_iff
    (P : PairWindowSpec) {x : Bool→Diagram (printedDiagramSpec S)}
    {F : Bool→RawReindexing (printedDiagramSpec S)}
    {W : Bool→List (PrintedRawFiniteRead L S)} {A : Finset (PrintedRawPairSource (a:=a))}
    (B : PrintedActualChartFiniteState P S k x F W A)
    (hF : ∀ b r i,(F b).perm r i=i)
    (b : Bool) (i : ℕ) (hi : (⟨b,k,i⟩ : PrintedRawPairSource)∈A) :
    P.splitCommonRaw S k b (B.pick b k i)↔P.splitCommonRaw S k b i := by
  have E := B.packet.splitCommon_iff P S k b (B.pick b k i)
  rw [B.picked_perm_eq hF b k i hi] at E
  exact E.symm

def endpointRoleClass (l : Bool) (K : ActiveClassKind (U.endpointPair l).occurs l)
    (c : ℕ) : U.EndpointClass l := by cases l <;> exact (K,c)

theorem endpointExistingRaw_eq_printedSlot (r : Rank a) (hr : r.1=k.1+1) (l : Bool)
    (he : (U.endpointPair l).privatePart l=true) (w : (scheduleNode S r).physicalParent)
    (K : ActiveClassKind (U.endpointPair l).occurs l) (c n : ℕ) :
    endpointExistingRaw r hr l he w (endpointRoleClass l K c) n=
      printedRawFirstMemberSlot S (U.endpointPair l) k r hr l w K (by simp [he]) c n := by
  cases l <;> rfl

theorem endpointExistingFreeColumn (l : Bool) (he : (U.endpointPair l).privatePart l=true)
    (i : ℕ) (hi : ¬(U.endpointPair l).splitCommonRaw S k l i) :
    ∃ d n, U.rawEndpointPrivateSplit S k l he d n=i := by
  let x := U.endpointSplitPosition S k l i
  have H : x.2.1=((U.endpointPair l).splitDigitRaw S k l i).1 := by cases l <;> rfl
  rcases h : x.2.1 with n|n
  · exact (hi ⟨n,H.symm.trans h⟩).elim
  · refine ⟨x.1,n,?_⟩
    have h' : x.2=⟨.inr n,he⟩ := Subtype.ext h
    change (U.endpointSplitPosition S k l).symm (x.1,⟨.inr n,he⟩)=i
    rw [←h']
    exact (U.endpointSplitPosition S k l).symm_apply_apply i

theorem actual_master_endpoint_existingFirstMember_role (M : ActualMasterBank U S k) (l : Bool)
    {F : Bool→RawReindexing (printedDiagramSpec S)} {W : Bool→List (PrintedRawFiniteRead L S)}
    {A : Finset (PrintedRawPairSource (a:=a))}
    (B : PrintedActualChartFiniteState (U.endpointPair l) S k (M.adjacentDiagram l) F W A)
    (hF : ∀ b r i,(F b).perm r i=i)
    (r : Rank a) (hr : r.1=k.1+1)
    (he : (U.endpointPair l).privatePart l=true) (w : (scheduleNode S r).physicalParent)
    (K : ActiveClassKind (U.endpointPair l).occurs l) (c : ℕ)
    (all : ∀ (T : Finset (EndpointExistingTrialPort S k)) (bits : T→Bool),
      ∀ N,∃ n≥N,∀ z : T,
        z.1.read r hr l he w (endpointRoleClass l K c) n M=bits z) :
    PrintedRoleTrialBase (S:=S) (P:=U.endpointPair l) (k:=k)
      (fun i : ℕ => i∉(B.packet.firstMembers l ((scheduleNode S r).physicalParentCode w) K.1 c).domain)
      (fun i=>printedMemberFreePort k r hr.symm l (fun j=>¬(U.endpointPair l).splitCommonRaw S k l j)
        A (B.pick l) (printedRawFirstMemberSlot S (U.endpointPair l) k r hr l w K (by simp [he]) c i))
      (M.adjacentDiagram l) := by
  let P := U.endpointPair l
  let free (j : ℕ) := ¬P.splitCommonRaw S k l j
  let J := printedMemberFreePorts k r l free A
  let : Fintype J := by unfold J printedMemberFreePorts; infer_instance
  have colGood (d : printedMemberPortLower k l free A) :
      ∃ p n,U.rawEndpointPrivateSplit S k l he p n=B.pick l k d.1.index :=
    by
      have hFree : free d.1.index := @memberPorts_lowerFree a k l free A d
      have hOld : (⟨l,k,d.1.index⟩ : PrintedRawPairSource)∈A := @memberPorts_rawAnchor a k l free A d
      exact endpointExistingFreeColumn l he _ (fun ht=>hFree ((picked_splitCommon_iff P B hF l _ hOld).mp ht))
  let f : J→EndpointExistingTrialPort S k
    | .inl d=>.lower (colGood d).choose (colGood d).choose_spec.choose
    | .inr d=>.upper d.1.rank (by rw [←one_add_one_eq_two,←add_assoc,←hr]; exact (Finset.mem_filter.mp d.2).2.2.symm)
      (B.pick l d.1.rank d.1.index)
  have hf : Injective f := by
    intro i j e
    cases i with
    | inl i =>
      cases j with
      | inr j => cases e
      | inl j =>
        have E : (colGood i).choose=(colGood j).choose ∧
            (colGood i).choose_spec.choose=(colGood j).choose_spec.choose := by
          simpa only [f,EndpointExistingTrialPort.lower.injEq] using e
        have Epair : ((colGood i).choose,(colGood i).choose_spec.choose)=
            ((colGood j).choose,(colGood j).choose_spec.choose) := Prod.ext E.1 E.2
        have H := congrArg (fun v : (scheduleNode S k).physicalParent×ℕ=>
          U.rawEndpointPrivateSplit S k l he v.1 v.2) Epair
        have ei : B.pick l k i.1.index=B.pick l k j.1.index :=
          (colGood i).choose_spec.choose_spec.symm.trans (H.trans (colGood j).choose_spec.choose_spec)
        have eq := B.pick_injOn_oldIndices l k
          ((PrintedActualChartFiniteState.mem_oldIndices l k _).2 (memberPorts_rawAnchor i))
          ((PrintedActualChartFiniteState.mem_oldIndices l k _).2 (memberPorts_rawAnchor j)) ei
        exact congrArg Sum.inl (memberPorts_lower_eq i j eq)
    | inr i =>
      cases j with
      | inl j => cases e
      | inr j =>
        have H : i.1.rank=j.1.rank ∧ B.pick l i.1.rank i.1.index=B.pick l j.1.rank j.1.index := by
          simpa only [f,EndpointExistingTrialPort.upper.injEq] using e
        have eq := B.pick_injOn_oldIndices l i.1.rank
          ((PrintedActualChartFiniteState.mem_oldIndices l i.1.rank _).2 (memberPorts_rawAnchor_upper i))
          ((PrintedActualChartFiniteState.mem_oldIndices l i.1.rank _).2 (by simpa only [H.1] using memberPorts_rawAnchor_upper j))
          (by simpa only [H.1] using H.2)
        apply congrArg Sum.inr
        apply Subtype.ext
        exact (PrintedRawPairSource.mk.injEq _ _ _ _ _ _).mpr
          ⟨(Finset.mem_filter.mp i.2).2.1.trans (Finset.mem_filter.mp j.2).2.1.symm,H.1,eq⟩
  refine finite_member_trial_from_bank _ _ f hf
    (fun n d=>d.read r hr l he w (endpointRoleClass l K c) n M) ?_ (fun T _=>all T)
  · intro n j
    have H := endpointExistingRaw_eq_printedSlot r hr l he w K c n
    cases j with
    | inl d =>
      change occurrenceReadRaw P S k (M.adjacentDiagram l)
        (.bit l k r hr.symm (printedRawFirstMemberSlot S P k r hr l w K (by change (!(U.endpointPair l).privatePart l)=false; simp [he]) c n)
          (B.pick l k d.1.index))=_
      rw [←H,M.adjacent_rawBit]
      exact congrArg (fun i=>M (.bit k r hr.symm (Quot.mk _
        (l,l,endpointExistingRaw r hr l he w (endpointRoleClass l K c) n,i))))
        (colGood d).choose_spec.choose_spec.symm
    | inr d =>
      let ht := (Finset.mem_filter.mp d.2).2.2
      change occurrenceReadRaw P S k (M.adjacentDiagram l)
        (.bit l r d.1.rank ht (B.pick l d.1.rank d.1.index)
          (printedRawFirstMemberSlot S P k r hr l w K (by change (!(U.endpointPair l).privatePart l)=false; simp [he]) c n))=_
      rw [←H,M.adjacent_rawBit]
      rfl

end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.actual_master_endpoint_existingFirstMember_role

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace CommonMiddleWindow
open IndependentMatching PrintedActualChartFiniteState
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a} {k : Rank a}
    {U : CommonMiddleWindow}

theorem finite_member_trial_from_injective_bank {P : PairWindowSpec}
    {x : Bool→Diagram (printedDiagramSpec S)} {J D : Type (u+1)}
    [Fintype J] (G : Finset ℕ) (port : ℕ→J→PrintedChartBitPort a)
    (f : J→D) (hf : Injective f) (digit : ℕ→ℕ) (hd : Injective digit) (read : ℕ→D→Bool)
    (hread : ∀ n j, (port (digit n) j).value S P k x=read n (f j))
    (all : ∀ (T : Finset D) (_ : ∀ d : T, ∃ j, f j=d) (bits : T→Bool),
      ∀ N,∃ n≥N,∀ d : T,read n d=bits d) :
    PrintedRoleTrialBase (S:=S) (P:=P) (k:=k) (· ∉ G) port x := by
  intro bits _ N
  let T := Finset.univ.image f
  have repr (d : T) : ∃ j, f j=d := by
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp d.2
    exact ⟨j,hj⟩
  obtain ⟨n,hn,h⟩ := trialBeyondFinite (f:=digit) hd (N∪G)
    (fun n=>∀ d : T,read n d=bits (repr d).choose) (all T repr _)
  refine ⟨digit n,fun hn' =>hn (Finset.mem_union_right _ hn'),
    fun hn'=>hn (Finset.mem_union_left _ hn'),fun j=>?_⟩
  let d : T := ⟨f j,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩
  exact (hread n j).trans ((h d).trans (congrArg bits (hf (repr d).choose_spec)))


def middleRoleClass (l : Bool) (K : ActiveClassKind (U.endpointPair l).occurs (!l))
    (c : ℕ) : U.IncidentClass l := by cases l <;> exact (K,c)

def middleRoleDigit (U : CommonMiddleWindow) (l : Bool) (j n : ℕ) : ℕ :=
  match l with
  | false=>middleOtherClassAndCopyCode U.rightPair false (U.twoSidedClass true n,j)
  | true=>middleOtherClassAndCopyCode U.leftPair true (U.twoSidedClass false n,j)

theorem middleRoleDigit_injective (U : CommonMiddleWindow) (l : Bool) (j : ℕ) :
    Injective (U.middleRoleDigit l j) := by
  intro n m e
  cases l
  · exact congrArg (fun v : U.IncidentClass true×ℕ=>v.1.2)
      ((middleOtherClassAndCopyCode U.rightPair false).injective e)
  · exact congrArg (fun v : U.IncidentClass false×ℕ=>v.1.2)
      ((middleOtherClassAndCopyCode U.leftPair true).injective e)

theorem middleExistingRaw_eq_printedSlot (r : Rank a) (hr : r.1=k.1+1) (l : Bool)
    (w : (scheduleNode S r).physicalParent)
    (K : ActiveClassKind (U.endpointPair l).occurs (!l)) (c j n : ℕ) :
    middleExistingRaw r hr l w (middleRoleClass l K c) j n=
      printedRawFirstMemberSlot S (U.endpointPair l) k r hr (!l) w K
        (by simp [U.adjacentMiddle_private l]) c (U.middleRoleDigit l j n) := by
  cases l with
  | false =>
    change (actualPairRankPosition S U.leftPair k r true).symm (w,_) =
      (actualPairRankPosition S U.leftPair k r true).symm (w,_)
    congr 2
  | true =>
    change (actualPairRankPosition S U.rightPair k r false).symm (w,_) =
      (actualPairRankPosition S U.rightPair k r false).symm (w,_)
    congr 2

theorem middleExistingFreeColumn (l : Bool) (i : ℕ)
    (hi : ¬(U.endpointPair l).splitCommonRaw S k (!l) i) :
    ∃ p j, ∃ op : Bool, (U.middleSplitPosition S k l).symm
      (p,if op then middlePhysicalColumn.symm (.inl (!l,j)) else .inr (.inr j))=i := by
  let x := U.middleSplitPosition S k l i
  rcases h : middlePhysicalColumn x.2 with ⟨side,j⟩|j
  · have E : x.2=middlePhysicalColumn.symm (.inl (side,j)) := middlePhysicalColumn.injective
      (h.trans (middlePhysicalColumn.apply_symm_apply _).symm)
    have Ei : (U.middleSplitPosition S k l).symm
        (x.1,middlePhysicalColumn.symm (.inl (side,j)))=i :=
      (congrArg (fun z=>(U.middleSplitPosition S k l).symm (x.1,z)) E.symm).trans
        ((U.middleSplitPosition S k l).symm_apply_apply i)
    have hs : side = !l := by
      by_contra hh
      have hl : side=l := by cases side <;> cases l <;> simp_all
      subst side
      have ID : (U.commonAdjacentReservoir l (!l)).raw U S k x.1 j=i := by
        cases l <;> exact Ei
      exact hi ⟨j, ID ▸ (commonAdjacentReservoir_position l (!l) x.1 j).2⟩
    subst side
    exact ⟨x.1,j,true,Ei⟩
  · have E : x.2=.inr (.inr j) := middlePhysicalColumn.injective (by exact h)
    refine ⟨x.1,j,false,?_⟩
    change (U.middleSplitPosition S k l).symm (x.1,.inr (.inr j))=i
    rw [←E]
    exact (U.middleSplitPosition S k l).symm_apply_apply i

theorem actual_master_middle_existingFirstMember_role (M : ActualMasterBank U S k) (l : Bool)
    {F : Bool→RawReindexing (printedDiagramSpec S)} {W : Bool→List (PrintedRawFiniteRead L S)}
    {A : Finset (PrintedRawPairSource (a:=a))}
    (B : PrintedActualChartFiniteState (U.endpointPair l) S k (M.adjacentDiagram l) F W A)
    (hF : ∀ b r i,(F b).perm r i=i)
    (r : Rank a) (hr : r.1=k.1+1) (w : (scheduleNode S r).physicalParent)
    (K : ActiveClassKind (U.endpointPair l).occurs (!l)) (c : ℕ)
    (all : ∀ (T : Finset (MiddleExistingTrialPort S k)) (bits : T→Bool),
      ∀ N,∃ n≥N,∀ z : T,z.1.read r hr l w (middleRoleClass l K c) 0 n M=bits z) :
    PrintedRoleTrialBase (S:=S) (P:=U.endpointPair l) (k:=k)
      (fun i : ℕ => i∉(B.packet.firstMembers (!l) ((scheduleNode S r).physicalParentCode w) K.1 c).domain)
      (fun i=>printedMemberFreePort k r hr.symm (!l) (fun j=>¬(U.endpointPair l).splitCommonRaw S k (!l) j)
        A (B.pick (!l)) (printedRawFirstMemberSlot S (U.endpointPair l) k r hr (!l) w K
          (by simp [U.adjacentMiddle_private l]) c i)) (M.adjacentDiagram l) := by
  let P := U.endpointPair l
  let free (j : ℕ) := ¬P.splitCommonRaw S k (!l) j
  let J := printedMemberFreePorts k r (!l) free A
  let : Fintype J := by unfold J printedMemberFreePorts; infer_instance
  have colGood (d : printedMemberPortLower k (!l) free A) :
      ∃ p n, ∃ op : Bool, (U.middleSplitPosition S k l).symm
        (p,if op then middlePhysicalColumn.symm (.inl (!l,n)) else .inr (.inr n))=
          B.pick (!l) k d.1.index :=
    by
      have hFree : free d.1.index := @memberPorts_lowerFree a k (!l) free A d
      have hOld : (⟨!l,k,d.1.index⟩ : PrintedRawPairSource)∈A := @memberPorts_rawAnchor a k (!l) free A d
      exact middleExistingFreeColumn l _ (fun ht=>hFree ((picked_splitCommon_iff P B hF (!l) _ hOld).mp ht))
  let warp (s : Rank a) : Equiv.Perm ℕ := if l then (U.switchWholeTower S k).perm s else Equiv.refl _
  let f : J→MiddleExistingTrialPort S k
    | .inl d=>.lower (colGood d).choose (colGood d).choose_spec.choose
      (colGood d).choose_spec.choose_spec.choose
    | .inr d=>.upper d.1.rank (by rw [←one_add_one_eq_two,←add_assoc,←hr]; exact (Finset.mem_filter.mp d.2).2.2.symm)
      ((warp d.1.rank).symm (B.pick (!l) d.1.rank d.1.index))
  have hf : Injective f := by
    intro i j e
    cases i with
    | inl i =>
      cases j with
      | inr j => cases e
      | inl j =>
        have E : (colGood i).choose=(colGood j).choose ∧
            (colGood i).choose_spec.choose=(colGood j).choose_spec.choose ∧
            (colGood i).choose_spec.choose_spec.choose=(colGood j).choose_spec.choose_spec.choose := by
          simpa only [f,MiddleExistingTrialPort.lower.injEq] using e
        have Epair : ((colGood i).choose,(colGood i).choose_spec.choose,(colGood i).choose_spec.choose_spec.choose)=
            ((colGood j).choose,(colGood j).choose_spec.choose,(colGood j).choose_spec.choose_spec.choose) :=
          Prod.ext E.1 (Prod.ext E.2.1 E.2.2)
        have H := congrArg (fun (v : (scheduleNode S k).physicalParent×ℕ×Bool)=>
          (U.middleSplitPosition S k l).symm
            (v.1,if v.2.2 then middlePhysicalColumn.symm (.inl (!l,v.2.1)) else .inr (.inr v.2.1))) Epair
        have ei : B.pick (!l) k i.1.index=B.pick (!l) k j.1.index :=
          (colGood i).choose_spec.choose_spec.choose_spec.symm.trans
            (H.trans (colGood j).choose_spec.choose_spec.choose_spec)
        have eq := B.pick_injOn_oldIndices (!l) k
          ((PrintedActualChartFiniteState.mem_oldIndices (!l) k _).2 (memberPorts_rawAnchor i))
          ((PrintedActualChartFiniteState.mem_oldIndices (!l) k _).2 (memberPorts_rawAnchor j)) ei
        exact congrArg Sum.inl (memberPorts_lower_eq i j eq)
    | inr i =>
      cases j with
      | inl j => cases e
      | inr j =>
        have H : i.1.rank=j.1.rank ∧
            (warp i.1.rank).symm (B.pick (!l) i.1.rank i.1.index)=
            (warp j.1.rank).symm (B.pick (!l) j.1.rank j.1.index) := by
          simpa only [f,MiddleExistingTrialPort.upper.injEq] using e
        have hEq : B.pick (!l) i.1.rank i.1.index=B.pick (!l) i.1.rank j.1.index := by
          apply (warp i.1.rank).symm.injective
          simpa only [H.1] using H.2
        have eq := B.pick_injOn_oldIndices (!l) i.1.rank
          ((PrintedActualChartFiniteState.mem_oldIndices (!l) i.1.rank _).2 (memberPorts_rawAnchor_upper i))
          ((PrintedActualChartFiniteState.mem_oldIndices (!l) i.1.rank _).2
            (by simpa only [H.1] using memberPorts_rawAnchor_upper j)) hEq
        apply congrArg Sum.inr
        apply Subtype.ext
        exact (PrintedRawPairSource.mk.injEq _ _ _ _ _ _).mpr
          ⟨(Finset.mem_filter.mp i.2).2.1.trans (Finset.mem_filter.mp j.2).2.1.symm,H.1,eq⟩
  refine finite_member_trial_from_injective_bank _ _ f hf (U.middleRoleDigit l 0)
    (U.middleRoleDigit_injective l 0)
    (fun n d=>d.read r hr l w (middleRoleClass l K c) 0 n M) ?_ (fun T _=>all T)
  · intro n j
    have H := middleExistingRaw_eq_printedSlot r hr l w K c 0 n
    cases j with
    | inl d =>
      change occurrenceReadRaw P S k (M.adjacentDiagram l)
        (.bit (!l) k r hr.symm (printedRawFirstMemberSlot S P k r hr (!l) w K
          (by change (!(U.endpointPair l).privatePart (!l))=false; simp [U.adjacentMiddle_private l]) c (U.middleRoleDigit l 0 n)) (B.pick (!l) k d.1.index))=_
      rw [←H,M.adjacent_rawBit]
      have hRead (p : (scheduleNode S k).physicalParent) (j : ℕ) (op : Bool) :
          (MiddleExistingTrialPort.lower p j op).read r hr l w (middleRoleClass l K c) 0 n M=
          M (.bit k r hr.symm (Quot.mk _ (l,!l,middleExistingRaw r hr l w (middleRoleClass l K c) 0 n,
            (U.middleSplitPosition S k l).symm
              (p,if op then middlePhysicalColumn.symm (.inl (!l,j)) else .inr (.inr j))))) := by
        cases op <;> rfl
      change _ = (MiddleExistingTrialPort.lower (colGood d).choose (colGood d).choose_spec.choose
        (colGood d).choose_spec.choose_spec.choose).read r hr l w (middleRoleClass l K c) 0 n M
      rw [hRead]
      exact congrArg (fun i=>M (.bit k r hr.symm (Quot.mk _
        (l,!l,middleExistingRaw r hr l w (middleRoleClass l K c) 0 n,i))))
        (colGood d).choose_spec.choose_spec.choose_spec.symm
    | inr d =>
      let ht := (Finset.mem_filter.mp d.2).2.2
      change occurrenceReadRaw P S k (M.adjacentDiagram l)
        (.bit (!l) r d.1.rank ht (B.pick (!l) d.1.rank d.1.index)
          (printedRawFirstMemberSlot S P k r hr (!l) w K (by change (!(U.endpointPair l).privatePart (!l))=false; simp [U.adjacentMiddle_private l]) c
            (U.middleRoleDigit l 0 n)))=_
      rw [←H,M.adjacent_rawBit]
      have hw : (if l then (U.switchWholeTower S k).perm d.1.rank
          ((warp d.1.rank).symm (B.pick (!l) d.1.rank d.1.index))
          else (warp d.1.rank).symm (B.pick (!l) d.1.rank d.1.index))=
          B.pick (!l) d.1.rank d.1.index := by
        cases l <;> simp [warp]
      exact congrArg (fun i=>M (.bit r d.1.rank ht (Quot.mk _
        (l,!l,i,middleExistingRaw r hr l w (middleRoleClass l K c) 0 n)))) hw.symm

end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.actual_master_middle_existingFirstMember_role

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

namespace CommonMiddleWindow
open PrintedPairedChronologicalBlueprint
variable {a : Ordinal.{u}} {L : LadderSystem.{u}} {S : PrintedSchedule L a} {k : Rank a}
    {U : CommonMiddleWindow}

private theorem opposite_of_not_same (b l : Bool) (h : b≠l) : b= !l := by
  cases b <;> cases l <;> simp_all

theorem ActualMasterTrialBanks.literalFreshClassTrials (M : ActualMasterBank U S k)
    (banks : ActualMasterTrialBanks M) (l : Bool)
    {P₀ : TypedPairFinitePackets a} {V : Set ((U.endpointPair l).ExactPairChart S k)}
    (T : PrintedPairedChronologicalBlueprint S (U.endpointPair l) k (M.adjacentDiagram l) P₀ V) :
    T.LiteralFreshClassTrials := by
  let hF : ∀ b r i,(IdPair (S:=S) b).perm r i=i := fun _ _ _=>rfl
  constructor
  · intro n C r hr key _ b J _ _ _
    by_cases h : b=l
    · subst b
      exact actual_master_endpoint_newFirstClass_role M l C hF r hr
        (T.sourceParent C l r J) (( (U.endpointPair l).classDigitRaw S k r hr l J).1)
        (banks.newEndpoint l r hr _ _)
    · have e := opposite_of_not_same b l h
      subst b
      exact actual_master_middle_newFirstClass_role M l C hF r hr
        (T.sourceParent C (!l) r J) (((U.endpointPair l).classDigitRaw S k r hr (!l) J).1)
        (banks.newMiddle r hr l _ _)
  · intro n C q r hq hr h b hb key _ J _ _
    have e := adjacentExtra_is_endpoint (U:=U) l b hb
    subst b
    exact actual_master_newExtraClass_role M l C hF q r h hq hr hb
      (T.sourceParent C l r J) (banks.newExtra q r h hq hr l hb _)

theorem ActualMasterTrialBanks.literalExistingClassTrials (M : ActualMasterBank U S k)
    (banks : ActualMasterTrialBanks M) (l : Bool)
    {P₀ : TypedPairFinitePackets a} {V : Set ((U.endpointPair l).ExactPairChart S k)}
    (T : PrintedPairedChronologicalBlueprint S (U.endpointPair l) k (M.adjacentDiagram l) P₀ V) :
    T.LiteralExistingClassTrials := by
  let hF : ∀ b r i,(IdPair (S:=S) b).perm r i=i := fun _ _ _=>rfl
  constructor
  · intro n C r hr b hb J G
    by_cases h : b=l
    · subst b
      have he : (U.endpointPair l).privatePart l=true := by
        cases e : (U.endpointPair l).privatePart l with
        | false => rw [e] at hb; contradiction
        | true => rfl
      exact actual_master_endpoint_existingFirstMember_role M l C hF r hr.symm he
        (T.sourceParent C l r J) G.K G.iC
        (fun F bits N => (banks.firstMember r hr.symm l _).2 he _ F bits N)
    · have e := opposite_of_not_same b l h
      subst b
      exact actual_master_middle_existingFirstMember_role M l C hF r hr.symm
        (T.sourceParent C (!l) r J) G.K G.iC
        (fun F bits N => (banks.firstMember r hr.symm l _).1 _ 0 F bits N)
  · intro n C q r hq hr h b hb J G
    have e := adjacentExtra_is_endpoint (U:=U) l b hb
    subst b
    exact actual_master_existingExtraMember_role M l C hF q r h hq hr hb
      (T.sourceParent C l r J) G.iC
      (fun F bits hf N=>(banks.extraMember q r hq hr l hb _ F bits).1 hf _ N)

end CommonMiddleWindow
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.ActualMasterTrialBanks.literalFreshClassTrials
#print axioms InvariantsUniversality.Chapter4.Interval.CommonMiddleWindow.ActualMasterTrialBanks.literalExistingClassTrials
