import IUPrintedChronologicalVertexDispatchFused

universe u

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000

namespace TypedPairFinitePackets

/-- A stable class promise cannot be supplied only by the default completion
of an unassigned cell: an unassigned index can still be sent to a fresh,
different target index in an actual finite extension. -/
theorem stableFirstClass_graph {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (B : TypedPairFinitePackets a) (P : PairWindowSpec) (S : PrintedSchedule L a)
    (k r : Rank a) (hr : r.1=k.1+1) (b : Bool) (i : ℕ) (key : PrintedFirstClassKey)
    (h : B.stableFirstClass P S k r hr b i key) :
    ((P.firstClassKey S k r hr b i).2.2,key.2.2)∈
      (B.firstClasses (pairRawParentKey P S k r b i) (P.firstClassKey S k r hr b i).2.1).graph := by
  let c : PrintedLocalMatchCell a :=
    .firstClass (pairRawParentKey P S k r b i) (P.firstClassKey S k r hr b i).2.1
  let j := (P.firstClassKey S k r hr b i).2.2
  let m := key.2.2
  have hyp (C : TypedPairFinitePackets a) (hCB : C.Includes B) : (C.cell c).perm j=m := by
    have H := congrArg (fun q : PrintedFirstClassKey=>q.2.2) (h C hCB)
    change (P.classDigitRaw S k r hr b ((C.installedReindex P S k b).perm r i)).2.1=m at H
    rw [C.first_read] at H
    exact H
  change (j,m)∈(B.cell c).graph
  by_cases hj : j∈(B.cell c).domain
  · obtain ⟨q,hq⟩ := (B.cell c).hasRange ⟨j,hj⟩
    have hp := (B.cell c).perm_matches hq
    have he := hp.symm.trans (hyp B (fun _=>Finset.Subset.refl _))
    exact he ▸ hq
  · obtain ⟨q,hq⟩ := Infinite.exists_notMem_finset (insert m (B.cell c).range)
    have hqm : q≠m := fun e=>hq (e.symm ▸ Finset.mem_insert_self _ _)
    have hq' : q∉(B.cell c).range := fun hh=>hq (Finset.mem_insert_of_mem hh)
    let C := B.insertFresh c j q hj hq'
    have hC : C.Includes B := B.insertFresh_monotone c j q hj hq'
    have hp := (C.cell c).perm_matches (B.insertFresh_contains c j q hj hq')
    exact (hqm (hp.symm.trans (hyp C hC))).elim

theorem stableExtraClass_graph {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (B : TypedPairFinitePackets a) (P : PairWindowSpec) (S : PrintedSchedule L a)
    (k r : Rank a) (hr : r.1=k.1+2) (b : Bool) (hb : P.extra b=true) (i : ℕ)
    (key : PrintedExtraClassKey)
    (h : B.stableExtraClass P S k r hr b hb i key) :
    ((P.extraClassKey S k r hr b hb i).2,key.2)∈
      (B.extraClasses b (pairRawParentKey P S k r b i)).graph := by
  let c : PrintedLocalMatchCell a := .extraClass b (pairRawParentKey P S k r b i)
  let j := (P.extraClassKey S k r hr b hb i).2
  let m := key.2
  have hyp (C : TypedPairFinitePackets a) (hCB : C.Includes B) : (C.cell c).perm j=m := by
    have H := congrArg (fun q : PrintedExtraClassKey=>q.2) (h C hCB)
    change (P.extraDigitRaw S k r hr b hb ((C.installedReindex P S k b).perm r i)).1=m at H
    rw [C.extra_read] at H
    exact H
  change (j,m)∈(B.cell c).graph
  by_cases hj : j∈(B.cell c).domain
  · obtain ⟨q,hq⟩ := (B.cell c).hasRange ⟨j,hj⟩
    have hp := (B.cell c).perm_matches hq
    have he := hp.symm.trans (hyp B (fun _=>Finset.Subset.refl _))
    exact he ▸ hq
  · obtain ⟨q,hq⟩ := Infinite.exists_notMem_finset (insert m (B.cell c).range)
    have hqm : q≠m := fun e=>hq (e.symm ▸ Finset.mem_insert_self _ _)
    have hq' : q∉(B.cell c).range := fun hh=>hq (Finset.mem_insert_of_mem hh)
    let C := B.insertFresh c j q hj hq'
    have hC : C.Includes B := B.insertFresh_monotone c j q hj hq'
    have hp := (C.cell c).perm_matches (B.insertFresh_contains c j q hj hq')
    exact (hqm (hp.symm.trans (hyp C hC))).elim

end TypedPairFinitePackets
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.TypedPairFinitePackets.stableFirstClass_graph
#print axioms InvariantsUniversality.Chapter4.Interval.TypedPairFinitePackets.stableExtraClass_graph


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000

namespace PrintedPairedChronologicalBlueprint
open PrintedChartSlotDemand
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {P : PairWindowSpec} {k : Rank a} {x : Bool→Diagram (printedDiagramSpec S)}
    {B : TypedPairFinitePackets a} {U : Set (P.ExactPairChart S k)}

def sourceIndex (T : PrintedPairedChronologicalBlueprint S P k x B U) {n : ℕ}
    (C : T.Stage n) (b : Bool) (r : Rank a) (j : ℕ) : ℕ :=
  ((C.packet.installedReindex P S k b).perm r).symm j

structure FirstMemberSetup (T : PrintedPairedChronologicalBlueprint S P k x B U) {n : ℕ}
    (C : T.Stage n) (r : Rank a) (hr : k.1+1=r.1) (b : Bool)
    (hb : (!(P.privatePart b))=false) (J : ℕ) where
  K : ActiveClassKind P.occurs b
  iC : ℕ
  jC : ℕ
  j : ℕ
  exactTarget : P.classDigitRaw S k r hr.symm b J=
    ⟨K,jC,classMemberRaw K.1 (fun t=> !(P.privatePart t)) b K.2.2 hb j⟩
  installedClass : (iC,jC)∈
    (C.packet.firstClasses ((scheduleNode S r).physicalParentCode (T.sourceParent C b r J)) K.1).graph
  sourceKey : P.firstClassKey S k r hr.symm b (T.sourceIndex C b r J)=
    ((scheduleNode S r).physicalParentCode (T.sourceParent C b r J),K.1,iC)
  scores : ∀ m,(⟨b,k,m⟩ : PrintedRawPairSource)∈T.active n → P.splitCommonRaw S k b m →
    occurrenceReadRaw P S k x (.bit b k r hr (T.sourceIndex C b r J) (C.pick b k m)) =
      occurrenceReadRaw P S k (fun d=>P.exactChartDiagram S k d T.center) (.bit b k r hr J m)

theorem firstMemberSetup (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (n : Fin T.order.length) (C : T.Stage n.1) (M : T.Registry C)
    (gap : PrintedWidthTwo (L:=L) a) (hx : P.PhysicalPairCompatible S k x)
    (r : Rank a) (hr : k.1+1=r.1) (b : Bool) (hb : (!(P.privatePart b))=false) (J : ℕ)
    (hJ : (⟨b,r,J⟩ : PrintedRawPairSource)∈T.R)
    (hN : T.order.get n=.vertex r (P.vertexOwner S k r b J)) :
    Nonempty (T.FirstMemberSetup C r hr b hb J) := by
  let d : PrintedRawPairSource (a:=a) := ⟨b,r,J⟩
  have hP : T.order.get n=principal S P k d := by
    unfold principal
    rw [dite_eq_right (fun h=>Bool.false_ne_true (hb.symm.trans h.2))]
    exact hN
  have hF := (T.class_before_member_at n d hJ hP).1 hr.symm hb
  let key := P.firstClassKey S k r hr.symm b J
  change firedBefore T.order n.1 (.first r key) at hF
  obtain ⟨A⟩ := M.first r key hF
  let u := T.sourceIndex C b r J
  let K := (P.classDigitRaw S k r hr.symm b J).1
  let iC := (P.firstClassKey S k r hr.symm b u).2.2
  let jC := (P.firstClassKey S k r hr.symm b J).2.2
  let raw := classMemberRaw K.1 (fun t=> !(P.privatePart t)) b K.2.2 hb
  let j := raw.symm (P.classDigitRaw S k r hr.symm b J).2.2
  have hTarget : P.classDigitRaw S k r hr.symm b J=⟨K,jC,raw j⟩ := by
    dsimp only [j]
    rw [Equiv.apply_symm_apply]
    rfl
  have hImage : (C.packet.installedReindex P S k b).perm r u=J :=
    Equiv.apply_symm_apply _ _
  have hCode := C.packet.first_read P S k r hr.symm b u
  rw [hImage] at hCode
  have hK : (P.classDigitRaw S k r hr.symm b u).1=K := (congrArg Sigma.fst hCode).symm
  have hKey : P.firstClassKey S k r hr.symm A.s A.i=P.firstClassKey S k r hr.symm b u := by
    apply (C.packet.firstKey_iff P S gap k r hr.symm A.s b A.i u).1
    rw [hImage]
    exact A.held C.packet (fun _=>Finset.Subset.refl _)
  have hHeld := (C.packet.stableFirstClass_irrel_member P S gap k r hr.symm A.s b A.i u key hKey).1 A.held
  have hGraph := C.packet.stableFirstClass_graph P S k r hr.symm b u key hHeld
  have hK' : (P.firstClassKey S k r hr.symm b u).2.1=K.1 := congrArg Subtype.val hK
  rw [hK'] at hGraph
  have hSource : P.firstClassKey S k r hr.symm b u=
      ((scheduleNode S r).physicalParentCode (T.sourceParent C b r J),K.1,iC) := by
    exact Prod.ext rfl (Prod.ext hK' rfl)
  refine ⟨⟨K,iC,jC,j,hTarget,hGraph,hSource,?_⟩⟩
  exact C.firstClassMemo_on_every_side gap hx (T.active_closed n.1).1 T.center r hr A.s A.i A.j
    A.scores b u J hKey A.targetKey

structure ExtraMemberSetup (T : PrintedPairedChronologicalBlueprint S P k x B U) {n : ℕ}
    (C : T.Stage n) (q r : Rank a) (hq : q.1=k.1+1) (hr : r.1=k.1+2)
    (h : q.1+1=r.1) (b : Bool) (hb : P.extra b=true) (J : ℕ) where
  iC : ℕ
  jC : ℕ
  j : ℕ
  exactTarget : P.extraDigitRaw S k r hr b hb J=(jC,j)
  installedClass : (iC,jC)∈(C.packet.extraClasses b ((scheduleNode S r).physicalParentCode
    (T.sourceParent C b r J))).graph
  sourceKey : P.extraClassKey S k r hr b hb (T.sourceIndex C b r J)=
    ((scheduleNode S r).physicalParentCode (T.sourceParent C b r J),iC)
  scores : ∀ m,(⟨b,q,m⟩ : PrintedRawPairSource)∈T.active n →
    (P.classDigitRaw S k q hq b m).1.1=.twoSided →
      occurrenceReadRaw P S k x (.bit b q r h (T.sourceIndex C b r J) (C.pick b q m)) =
        occurrenceReadRaw P S k (fun d=>P.exactChartDiagram S k d T.center) (.bit b q r h J m)

theorem extraMemberSetup (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (n : Fin T.order.length) (C : T.Stage n.1) (M : T.Registry C)
    (gap : PrintedWidthTwo (L:=L) a) (hx : P.PhysicalPairCompatible S k x)
    (q r : Rank a) (hq : q.1=k.1+1) (hr : r.1=k.1+2) (h : q.1+1=r.1)
    (b : Bool) (hb : P.extra b=true) (J : ℕ)
    (hJ : (⟨b,r,J⟩ : PrintedRawPairSource)∈T.R)
    (hN : T.order.get n=.vertex r (P.vertexOwner S k r b J)) :
    Nonempty (T.ExtraMemberSetup C q r hq hr h b hb J) := by
  let d : PrintedRawPairSource (a:=a) := ⟨b,r,J⟩
  have hn : r.1≠k.1+1 := by
    rw [hr,←one_add_one_eq_two,←add_assoc]
    exact (lt_add_one (k.1+1)).ne.symm
  have hP : T.order.get n=principal S P k d := by
    unfold principal
    rw [dite_eq_right (fun h=>hn h.1)]
    exact hN
  have hF := (T.class_before_member_at n d hJ hP).2 hr hb
  let key := P.extraClassKey S k r hr b hb J
  change firedBefore T.order n.1 (.extra r b key) at hF
  obtain ⟨A⟩ := M.extra r b key hF
  let u := T.sourceIndex C b r J
  have hImage : (C.packet.installedReindex P S k b).perm r u=J := Equiv.apply_symm_apply _ _
  have hKey : P.extraClassKey S k r hr b hb A.i=P.extraClassKey S k r hr b hb u := by
    apply (C.packet.extraKey_iff P S gap k r hr b hb A.i u).1
    rw [hImage]
    exact A.held C.packet (fun _=>Finset.Subset.refl _)
  have hHeld := (C.packet.stableExtraClass_irrel_member P S gap k r hr b hb A.i u key hKey).1 A.held
  have hGraph := C.packet.stableExtraClass_graph P S k r hr b hb u key hHeld
  refine ⟨⟨(P.extraClassKey S k r hr b hb u).2,(P.extraDigitRaw S k r hr b hb J).1,
    (P.extraDigitRaw S k r hr b hb J).2,rfl,hGraph,rfl,?_⟩⟩
  intro m hm hc
  have transport (q' : Rank a) (hq' : q'.1=k.1+1) (h' : q'.1+1=r.1)
      (eq : q'=q)
      (lower : ∀ j,(⟨b,q',j⟩ : PrintedRawPairSource)∈T.active n.1 →
        (P.classDigitRaw S k q' hq' b j).1.1=.twoSided →
          occurrenceReadRaw P S k x (.bit b q' r h' A.i (C.pick b q' j)) =
            occurrenceReadRaw P S k (fun d=>P.exactChartDiagram S k d T.center) (.bit b q' r h' A.j j)) :
      occurrenceReadRaw P S k x (.bit b q r h A.i (C.pick b q m)) =
        occurrenceReadRaw P S k (fun d=>P.exactChartDiagram S k d T.center) (.bit b q r h A.j m) := by
    subst q'
    exact lower m hm hc
  have lower' := transport A.q A.hq A.hqr (Subtype.ext (A.hq.trans hq.symm)) A.scores
  let G := C.packet.installedMotion P S gap k
  have hM := C.placed b q m hm C.packet (fun _=>Finset.Subset.refl _)
  change (G.side b).perm q (C.pick b q m)=m at hM
  have hSrc := (G.twoSided q hq b (C.pick b q m)).1 (by rwa [hM])
  exact (P.extraCommon_read_alias S k q r h hq hr b hb x hx _ _ _ hKey hSrc).symm.trans
    (lower'.trans (P.extraCommon_read_alias S k q r h hq hr b hb _
      (P.rawPairCompatible_of_chart S k T.center) _ _ _ A.targetKey hc))

end PrintedPairedChronologicalBlueprint
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPairedChronologicalBlueprint.firstMemberSetup
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPairedChronologicalBlueprint.extraMemberSetup


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

namespace PrintedPairedChronologicalBlueprint
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {P : PairWindowSpec} {k : Rank a} {x : Bool→Diagram (printedDiagramSpec S)}
    {B : TypedPairFinitePackets a} {U : Set (P.ExactPairChart S k)}

theorem FirstMemberSetup.target_fresh (T : PrintedPairedChronologicalBlueprint S P k x B U)
    {n : ℕ} (C : T.Stage n) (hClean : T.PhysicallyClean C)
    (r : Rank a) (hr : k.1+1=r.1) (b : Bool) (hb : (!(P.privatePart b))=false)
    (J : ℕ) (hJ : (⟨b,r,J⟩ : PrintedRawPairSource)∉T.active n)
    (A : T.FirstMemberSetup C r hr b hb J) :
    A.j∉(C.packet.firstMembers b ((scheduleNode S r).physicalParentCode
      (T.sourceParent C b r J)) A.K.1 A.iC).range := by
  let u := T.sourceIndex C b r J
  let p := pairRawParentKey P S k r b u
  let e := classMemberRaw A.K.1 (fun t=> !(P.privatePart t)) b A.K.2.2 hb
  have Hkey := congrArg Prod.snd A.sourceKey
  let uD := P.classDigitRaw S k r hr.symm b u
  have hK : uD.1=A.K := Subtype.ext (congrArg Prod.fst Hkey)
  have hI : uD.2.1=A.iC := congrArg Prod.snd Hkey
  obtain ⟨i,hI'⟩ : ∃ i,uD=⟨A.K,A.iC,e i⟩ := by
    rcases eu : uD with ⟨K,j,d⟩
    rw [eu] at hK hI
    dsimp only at hK hI
    subst K
    subst j
    exact ⟨e.symm d,(congrArg (fun m=>(⟨A.K,A.iC,m⟩ :
      FirstSuccessorChildDigit P.occurs (fun t=> !(P.privatePart t)) b)) (e.apply_symm_apply d)).symm⟩
  have hRead := C.packet.first_read P S k r hr.symm b u
  change (P.classDigitRaw S k r hr.symm b ((C.packet.installedReindex P S k b).perm r u))=
    typedClassChildPermutation P.occurs (fun t=> !(P.privatePart t)) b
      (C.packet.firstClasses p) (C.packet.firstMembers b p) uD at hRead
  have hInv : (C.packet.installedReindex P S k b).perm r u=J := Equiv.apply_symm_apply _ _
  rw [hInv,A.exactTarget,hI'] at hRead
  have hMem :
      e A.j=typedClassMemberPermutation A.K.1 (fun t=> !(P.privatePart t)) b A.K.2.2
        (C.packet.firstMembers b p A.K.1 A.iC) (e i) := by
    have H : (⟨A.K,(A.jC,e A.j)⟩ : FirstSuccessorChildDigit P.occurs (fun t=> !(P.privatePart t)) b) =
      ⟨A.K,((C.packet.firstClasses p A.K.1).perm A.iC,
        typedClassMemberPermutation A.K.1 (fun t=> !(P.privatePart t)) b A.K.2.2
          (C.packet.firstMembers b p A.K.1 A.iC) (e i))⟩ := hRead
    exact congrArg Prod.snd (eq_of_heq (Sigma.mk.inj_iff.mp H).2)
  rw [typedClassMemberPermutation,dite_eq_right (fun h=>Bool.false_ne_true (hb.symm.trans h))] at hMem
  change e A.j=e ((C.packet.firstMembers b p A.K.1 A.iC).perm (e.symm (e i))) at hMem
  rw [Equiv.symm_apply_apply] at hMem
  have hPerm := (e.injective hMem).symm
  apply C.packet.target_fresh_of_inverse_real P S k C.finite _ hClean b r J hJ
    (.firstMember b p A.K.1 A.iC) i A.j hPerm
  let d : PrintedRawPairSource (a:=a) := ⟨b,r,u⟩
  change d∈(PrintedLocalMatchCell.firstMember b p A.K.1 A.iC).realAnchors S P k i
  have hRank : k.1+1<a := hr ▸ r.2
  have hD : d∈PrintedRawPairSource.atPhysicalChild S P k r b p
      ((printedChildAtFirst P k r b hr.symm).symm ⟨A.K,A.iC,e i⟩) := by
    apply (PrintedRawPairSource.atPhysicalChild_mk_iff S P k r b p u _).2
    refine ⟨rfl,?_⟩
    apply (printedChildAtFirst P k r b hr.symm).injective
    rw [Equiv.apply_symm_apply]
    exact hI'
  rcases r with ⟨r,hrA⟩
  change k.1+1=r at hr
  subst r
  simpa only [PrintedLocalMatchCell.realAnchors,PrintedLocalMatchCell.rawAnchors,
    dite_eq_left hRank,dite_eq_left A.K.2,dite_eq_left hb] using hD

theorem ExtraMemberSetup.target_fresh (T : PrintedPairedChronologicalBlueprint S P k x B U)
    {n : ℕ} (C : T.Stage n) (hClean : T.PhysicallyClean C)
    (q r : Rank a) (hq : q.1=k.1+1) (hr : r.1=k.1+2) (h : q.1+1=r.1)
    (b : Bool) (hb : P.extra b=true)
    (J : ℕ) (hJ : (⟨b,r,J⟩ : PrintedRawPairSource)∉T.active n)
    (A : T.ExtraMemberSetup C q r hq hr h b hb J) :
    A.j∉(C.packet.extraMembers b ((scheduleNode S r).physicalParentCode
      (T.sourceParent C b r J)) A.iC).range := by
  let u := T.sourceIndex C b r J
  let p := pairRawParentKey P S k r b u
  let i := (P.extraDigitRaw S k r hr b hb u).2
  have hI : (P.extraDigitRaw S k r hr b hb u).1=A.iC := congrArg Prod.snd A.sourceKey
  have hRead := C.packet.extra_read P S k r hr b hb u
  have hInv : (C.packet.installedReindex P S k b).perm r u=J := Equiv.apply_symm_apply _ _
  rw [hInv,A.exactTarget] at hRead
  have hPerm := congrArg Prod.snd hRead
  change A.j=(C.packet.extraMembers b p (P.extraDigitRaw S k r hr b hb u).1).perm i at hPerm
  rw [hI] at hPerm
  apply C.packet.target_fresh_of_inverse_real P S k C.finite _ hClean b r J hJ
    (.extraMember b p A.iC) i A.j hPerm.symm
  let d : PrintedRawPairSource (a:=a) := ⟨b,r,u⟩
  change d∈(PrintedLocalMatchCell.extraMember b p A.iC).realAnchors S P k i
  have hRank : k.1+2<a := hr ▸ r.2
  have hD : d∈PrintedRawPairSource.atPhysicalChild S P k r b p
      ((printedChildAtExtra P k r b hr hb).symm (A.iC,i)) := by
    apply (PrintedRawPairSource.atPhysicalChild_mk_iff S P k r b p u _).2
    refine ⟨rfl,?_⟩
    apply (printedChildAtExtra P k r b hr hb).injective
    rw [Equiv.apply_symm_apply]
    exact Prod.ext hI rfl
  rcases r with ⟨r,hrA⟩
  change r=k.1+2 at hr
  subst r
  simpa only [PrintedLocalMatchCell.realAnchors,PrintedLocalMatchCell.rawAnchors,
    dite_eq_left hRank,dite_eq_left hb] using hD

end PrintedPairedChronologicalBlueprint
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPairedChronologicalBlueprint.FirstMemberSetup.target_fresh
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPairedChronologicalBlueprint.ExtraMemberSetup.target_fresh

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000

/-- With the class slot already installed, a free first-successor
member adds just its side-specific member-axis fact. Its whole
physical raw slot is then fixed under every later extension. -/
theorem TypedPairFinitePackets.installFirstMemberDemand {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (B : TypedPairFinitePackets a) (hf : B.facts.Finite)
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k r : Rank a) (hr : r.1=k.1+1)
    (s : Bool) (i j : ℕ)
    (hParent : ∀ p : ParentSpec r,(scheduleNode S r).parent=some p →
      B.stableVertex P S k p.rank.1 s (p.parent i) (p.parent j))
    (kind : ActiveClassKind P.occurs s) (a₀ a₁ m n : ℕ)
    (hp : (!(P.privatePart s))=false)
    (hX : P.classDigitRaw S k r hr s i =
      ⟨kind,a₀,classMemberRaw kind.1 (fun b=> !(P.privatePart b)) s kind.2.2 hp m⟩)
    (hY : P.classDigitRaw S k r hr s j =
      ⟨kind,a₁,classMemberRaw kind.1 (fun b=> !(P.privatePart b)) s kind.2.2 hp n⟩)
    (hClass : (a₀,a₁)∈(B.firstClasses (pairRawParentKey P S k r s i) kind.1).graph)
    (hFresh : let c : PrintedLocalMatchCell a := .firstMember s (pairRawParentKey P S k r s i) kind.1 a₀
      m∉(B.cell c).domain ∧ n∉(B.cell c).range) :
    ∃ C : TypedPairFinitePackets a, C.Includes B ∧ C.facts.Finite ∧ C.stableVertex P S k r s i j := by
  let c : PrintedLocalMatchCell a := .firstMember s (pairRawParentKey P S k r s i) kind.1 a₀
  let C := B.insertFresh c m n hFresh.1 hFresh.2
  have hBC : C.Includes B := B.insertFresh_monotone c m n hFresh.1 hFresh.2
  have hCF : C.facts.Finite := B.facts_finite_insertFresh hf c m n hFresh.1 hFresh.2
  have hM : (m,n)∈(C.cell c).graph := B.insertFresh_contains c m n hFresh.1 hFresh.2
  refine ⟨C,hBC,hCF,C.stableVertex_of_local P S k r s i j ?_ ?_⟩
  · exact fun p h => B.stableVertex_mono C hBC P S k _ s _ _ (hParent p h)
  · unfold legalLocalGraph
    have hlt : k.1<r.1 := (lt_add_one _).trans_eq hr.symm
    have hne : r≠k := fun e=>hlt.ne (congrArg Subtype.val e).symm
    rw [dite_eq_right hlt.not_gt,dite_eq_right hne,dite_eq_left hr]
    exact ⟨kind,a₀,a₁,hBC (.firstClass _ _) hClass,Or.inr ⟨hp,m,n,hM,hX,hY⟩⟩

theorem TypedPairFinitePackets.installExtraMemberDemand {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (B : TypedPairFinitePackets a) (hf : B.facts.Finite)
    (P : PairWindowSpec) (S : PrintedSchedule L a) (k r : Rank a) (hr : r.1=k.1+2)
    (s : Bool) (he : P.extra s=true) (i j : ℕ)
    (hParent : ∀ p : ParentSpec r,(scheduleNode S r).parent=some p →
      B.stableVertex P S k p.rank.1 s (p.parent i) (p.parent j))
    (a₀ a₁ m n : ℕ)
    (hX : P.extraDigitRaw S k r hr s he i=(a₀,m))
    (hY : P.extraDigitRaw S k r hr s he j=(a₁,n))
    (hClass : (a₀,a₁)∈(B.extraClasses s (pairRawParentKey P S k r s i)).graph)
    (hFresh : let c : PrintedLocalMatchCell a := .extraMember s (pairRawParentKey P S k r s i) a₀
      m∉(B.cell c).domain ∧ n∉(B.cell c).range) :
    ∃ C : TypedPairFinitePackets a, C.Includes B ∧ C.facts.Finite ∧ C.stableVertex P S k r s i j := by
  let c : PrintedLocalMatchCell a := .extraMember s (pairRawParentKey P S k r s i) a₀
  let C := B.insertFresh c m n hFresh.1 hFresh.2
  have hBC : C.Includes B := B.insertFresh_monotone c m n hFresh.1 hFresh.2
  have hCF : C.facts.Finite := B.facts_finite_insertFresh hf c m n hFresh.1 hFresh.2
  have hM : (m,n)∈(C.cell c).graph := B.insertFresh_contains c m n hFresh.1 hFresh.2
  refine ⟨C,hBC,hCF,C.stableVertex_of_local P S k r s i j ?_ ?_⟩
  · exact fun p h=>B.stableVertex_mono C hBC P S k _ s _ _ (hParent p h)
  · unfold legalLocalGraph
    have hUp : k.1+1<r.1 := by rw [hr,←one_add_one_eq_two,←add_assoc];exact lt_add_one _
    have hlt : k.1<r.1 := (lt_add_one _).trans hUp
    have hne : r≠k := fun e=>hlt.ne (congrArg Subtype.val e).symm
    rw [dite_eq_right hlt.not_gt,dite_eq_right hne,dite_eq_right hUp.ne.symm,dite_eq_left ⟨hr,he⟩]
    change ((P.extraDigitRaw S k r hr s he i).1,(P.extraDigitRaw S k r hr s he j).1)∈
        (C.extraClasses s (pairRawParentKey P S k r s i)).graph ∧
      ((P.extraDigitRaw S k r hr s he i).2,(P.extraDigitRaw S k r hr s he j).2)∈
        (C.extraMembers s (pairRawParentKey P S k r s i) (P.extraDigitRaw S k r hr s he i).1).graph
    rw [hX,hY]
    exact ⟨hBC (.extraClass _ _) hClass,hM⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.TypedPairFinitePackets.installFirstMemberDemand
#print axioms InvariantsUniversality.Chapter4.Interval.TypedPairFinitePackets.installExtraMemberDemand


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

/-- Free first-class member: its new raw port only asks for the
private lower bits and the upper bits. Common lower bits are
inherited from the actual class memo, and need not be free. -/
theorem printedDispatchFirstMember_of_free_ports {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k r : Rank a)
    (hr : k.1+1=r.1) (gap : PrintedWidthTwo (L:=L) a)
    (x : Bool→Diagram (printedDiagramSpec S)) (F : Bool→RawReindexing (printedDiagramSpec S))
    (hx : P.PhysicalPairCompatible S k (fun b=>(F b).map (x b)))
    (W : Bool→List (PrintedRawFiniteRead L S)) (A : Finset (PrintedRawPairSource (a:=a)))
    (B : PrintedActualChartFiniteState P S k x F W A)
    (c : P.ExactPairChart S k)
    (hZ : ∀ b R,R∈W b→R.targetHolds (P.exactChartDiagram S k b c))
    (b : Bool) (hb : (!(P.privatePart b))=false)
    (w : (scheduleNode S r).physicalParent) (J u iC jC j : ℕ)
    (K : ActiveClassKind P.occurs b)
    (hFresh : (⟨b,r,J⟩ : PrintedRawPairSource)∉A)
    (hParent : ∀ p : ParentSpec r,(scheduleNode S r).parent=some p →
      B.packet.stableVertex P S k p.rank.1 b ((scheduleNode S r).physicalParentCode w) (p.parent J))
    (hJ : P.classDigitRaw S k r hr.symm b J =
      ⟨K,jC,classMemberRaw K.1 (fun t=> !(P.privatePart t)) b K.2.2 hb j⟩)
    (hClass : (iC,jC)∈(B.packet.firstClasses ((scheduleNode S r).physicalParentCode w) K.1).graph)
    (hTarget : j∉(B.packet.firstMembers b ((scheduleNode S r).physicalParentCode w) K.1 iC).range)
    (hMemoClass : P.firstClassKey S k r hr.symm b ((F b).perm r u)=
      ((scheduleNode S r).physicalParentCode w,K.1,iC))
    (hMemo : ∀ m, (⟨b,k,m⟩ : PrintedRawPairSource)∈A → P.splitCommonRaw S k b m →
      occurrenceReadRaw P S k x (.bit b k r hr u (B.pick b k m)) =
      occurrenceReadRaw P S k (fun d=>P.exactChartDiagram S k d c) (.bit b k r hr J m))
    (hOldPaths : ∀ c d hd l j n u m,
      (PrintedRawFiniteRead.path d hd l j n u m : PrintedRawFiniteRead L S)∈W c →
      (⟨c,d,j⟩ : PrintedRawPairSource)∈A →
      (⟨c,(scheduleLadder L d hd n).1,m⟩ : PrintedRawPairSource)∈A)
    (hTrial : ∀ N : Finset ℕ, ∃ (i m : ℕ), m∉N ∧
      (actualPairRankPosition S P k r b ((F b).perm r i)).1=w ∧
      P.classDigitRaw S k r hr.symm b ((F b).perm r i) =
        ⟨K,iC,classMemberRaw K.1 (fun t=> !(P.privatePart t)) b K.2.2 hb m⟩ ∧
      (∀ n,(⟨b,k,n⟩ : PrintedRawPairSource)∈A → ¬P.splitCommonRaw S k b n →
        occurrenceReadRaw P S k x (.bit b k r hr i (B.pick b k n)) =
        occurrenceReadRaw P S k (fun d=>P.exactChartDiagram S k d c) (.bit b k r hr J n)) ∧
      ∀ t ht, ∀ p∈B.upperPorts (fun d=>P.exactChartDiagram S k d c) b r t ht J,
        occurrenceReadRaw P S k x (.bit b r t ht p.1 i)=p.2) :
    ∃ B' : PrintedActualChartFiniteState P S k x F W (A∪{⟨b,r,J⟩}), B'.packet.Includes B.packet := by
  let z := fun d=>P.exactChartDiagram S k d c
  let p := (scheduleNode S r).physicalParentCode w
  obtain ⟨i,m,hm,hP,hX,hPrivate,hUpper⟩ := hTrial (B.packet.firstMembers b p K.1 iC).domain
  let v := (F b).perm r i
  have hK : pairRawParentKey P S k r b v=p :=
    congrArg (scheduleNode S r).physicalParentCode hP
  have hp : ∀ a : ParentSpec r,(scheduleNode S r).parent=some a →
      B.packet.stableVertex P S k a.rank.1 b (a.parent v) (a.parent J) := by
    intro a ha
    have hs := ((printedDiagramAddressData S).nodeParent r).trans ha
    have hEq : a.parent v=p := (actualPairRankPosition_parent S P k r b a hs v).symm.trans hK
    rw [hEq]
    exact hParent a ha
  obtain ⟨G,hGB,hGF,hStable⟩ := B.packet.installFirstMemberDemand B.finite
    P S k r hr.symm b v J hp K iC jC m j hb hX hJ (by rw [hK];exact hClass)
      (by dsimp only; rw [hK]; exact ⟨hm,hTarget⟩)
  refine ⟨B.addOrdinarySuccessorPorts z hZ b k r hr J i hFresh hOldPaths G hGB hGF hStable ?_ hUpper,hGB⟩
  intro e he
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp he
  have hn' := (PrintedActualChartFiniteState.mem_oldIndices b k n).mp (Finset.mem_toList.mp hn)
  by_cases hc : P.splitCommonRaw S k b n
  · let l := B.pick b k n
    let L := (F b).perm k l
    have hMapped := B.placed b k n hn' B.packet (fun _=>Finset.Subset.refl _)
    have hs : P.splitCommonRaw S k b L := by
      apply ((B.packet.installedMotion P S gap k).split b L).mp
      change P.splitCommonRaw S k b ((B.packet.installedReindex P S k b).perm k L)
      rw [show (B.packet.installedReindex P S k b).perm k L=n from hMapped]
      exact hc
    have hKV : P.firstClassKey S k r hr.symm b v=(p,K.1,iC) := by
      change (pairRawParentKey P S k r b v,firstSuccessorClassOwner (P.classDigitRaw S k r hr.symm b v))=_
      rw [hK,hX]
      rfl
    have hOwner := P.firstClassCommon_same_owner S k r hr b b ((F b).perm r u) v L L
      (hMemoClass.trans hKV.symm) hs hs rfl
    have hScore := hx.bit_eq_of_owner hr b b ((F b).perm r u) L v L hOwner
    have hu := P.readBit_movetoImage S k k r hr F x b u l
    have hv := P.readBit_movetoImage S k k r hr F x b i l
    exact hv.symm.trans (hScore.symm.trans (hu.trans (hMemo n hn' hc)))
  · exact hPrivate n hn' hc

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedDispatchFirstMember_of_free_ports


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

/-- Free member of a fixed extra class. Precisely the lower two-sided
singleton columns are inherited; the other lower columns and all
upper rows are the actual free-port request. -/
theorem printedDispatchExtraMember_of_free_ports {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k q r : Rank a)
    (hq : q.1=k.1+1) (hr : r.1=k.1+2) (h : q.1+1=r.1) (gap : PrintedWidthTwo (L:=L) a)
    (x : Bool→Diagram (printedDiagramSpec S)) (F : Bool→RawReindexing (printedDiagramSpec S))
    (hx : P.PhysicalPairCompatible S k (fun b=>(F b).map (x b)))
    (W : Bool→List (PrintedRawFiniteRead L S)) (A : Finset (PrintedRawPairSource (a:=a)))
    (B : PrintedActualChartFiniteState P S k x F W A)
    (c : P.ExactPairChart S k)
    (hZ : ∀ b R,R∈W b→R.targetHolds (P.exactChartDiagram S k b c))
    (b : Bool) (hb : P.extra b=true)
    (w : (scheduleNode S r).physicalParent) (J u iC jC j : ℕ)
    (hFresh : (⟨b,r,J⟩ : PrintedRawPairSource)∉A)
    (hParent : ∀ p : ParentSpec r,(scheduleNode S r).parent=some p →
      B.packet.stableVertex P S k p.rank.1 b ((scheduleNode S r).physicalParentCode w) (p.parent J))
    (hJ : P.extraDigitRaw S k r hr b hb J=(jC,j))
    (hClass : (iC,jC)∈(B.packet.extraClasses b ((scheduleNode S r).physicalParentCode w)).graph)
    (hTarget : j∉(B.packet.extraMembers b ((scheduleNode S r).physicalParentCode w) iC).range)
    (hMemoClass : P.extraClassKey S k r hr b hb ((F b).perm r u)=
      ((scheduleNode S r).physicalParentCode w,iC))
    (hMemo : ∀ m, (⟨b,q,m⟩ : PrintedRawPairSource)∈A →
      (P.classDigitRaw S k q hq b m).1.1=.twoSided →
      occurrenceReadRaw P S k x (.bit b q r h u (B.pick b q m)) =
      occurrenceReadRaw P S k (fun d=>P.exactChartDiagram S k d c) (.bit b q r h J m))
    (hOldPaths : ∀ c d hd l j n u m,
      (PrintedRawFiniteRead.path d hd l j n u m : PrintedRawFiniteRead L S)∈W c →
      (⟨c,d,j⟩ : PrintedRawPairSource)∈A →
      (⟨c,(scheduleLadder L d hd n).1,m⟩ : PrintedRawPairSource)∈A)
    (hTrial : ∀ N : Finset ℕ, ∃ (i m : ℕ), m∉N ∧
      (actualPairRankPosition S P k r b ((F b).perm r i)).1=w ∧
      P.extraDigitRaw S k r hr b hb ((F b).perm r i)=(iC,m) ∧
      (∀ n,(⟨b,q,n⟩ : PrintedRawPairSource)∈A →
        (P.classDigitRaw S k q hq b n).1.1≠.twoSided →
        occurrenceReadRaw P S k x (.bit b q r h i (B.pick b q n)) =
        occurrenceReadRaw P S k (fun d=>P.exactChartDiagram S k d c) (.bit b q r h J n)) ∧
      ∀ t ht, ∀ p∈B.upperPorts (fun d=>P.exactChartDiagram S k d c) b r t ht J,
        occurrenceReadRaw P S k x (.bit b r t ht p.1 i)=p.2) :
    ∃ B' : PrintedActualChartFiniteState P S k x F W (A∪{⟨b,r,J⟩}), B'.packet.Includes B.packet := by
  let z := fun d=>P.exactChartDiagram S k d c
  let p := (scheduleNode S r).physicalParentCode w
  obtain ⟨i,m,hm,hP,hX,hPrivate,hUpper⟩ := hTrial (B.packet.extraMembers b p iC).domain
  let v := (F b).perm r i
  have hK : pairRawParentKey P S k r b v=p :=
    congrArg (scheduleNode S r).physicalParentCode hP
  have hp : ∀ a : ParentSpec r,(scheduleNode S r).parent=some a →
      B.packet.stableVertex P S k a.rank.1 b (a.parent v) (a.parent J) := by
    intro a ha
    have hs := ((printedDiagramAddressData S).nodeParent r).trans ha
    have hEq : a.parent v=p := (actualPairRankPosition_parent S P k r b a hs v).symm.trans hK
    rw [hEq]
    exact hParent a ha
  obtain ⟨G,hGB,hGF,hStable⟩ := B.packet.installExtraMemberDemand B.finite
    P S k r hr b hb v J hp iC jC m j hX hJ (by rw [hK];exact hClass)
      (by dsimp only; rw [hK]; exact ⟨hm,hTarget⟩)
  refine ⟨B.addOrdinarySuccessorPorts z hZ b q r h J i hFresh hOldPaths G hGB hGF hStable ?_ hUpper,hGB⟩
  intro e he
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp he
  have hn' := (PrintedActualChartFiniteState.mem_oldIndices b q n).mp (Finset.mem_toList.mp hn)
  by_cases hc : (P.classDigitRaw S k q hq b n).1.1=.twoSided
  · let l := B.pick b q n
    let low := (F b).perm q l
    have hMapped := B.placed b q n hn' B.packet (fun _=>Finset.Subset.refl _)
    have hs : (P.classDigitRaw S k q hq b low).1.1=.twoSided := by
      apply ((B.packet.installedMotion P S gap k).twoSided q hq b low).mp
      change (P.classDigitRaw S k q hq b ((B.packet.installedReindex P S k b).perm q low)).1.1=.twoSided
      rw [show (B.packet.installedReindex P S k b).perm q low=n from hMapped]
      exact hc
    have hKV : P.extraClassKey S k r hr b hb v=(p,iC) := by
      change (pairRawParentKey P S k r b v,(P.extraDigitRaw S k r hr b hb v).1)=_
      rw [hK,hX]
    have hOwner := P.extraClassCommon_same_owner S k q r h hq hr b hb ((F b).perm r u) v low low
      (hMemoClass.trans hKV.symm) hs hs rfl
    have hScore := hx.bit_eq_of_owner h b b ((F b).perm r u) low v low hOwner
    have hu := P.readBit_movetoImage S k q r h F x b u l
    have hv := P.readBit_movetoImage S k q r h F x b i l
    exact hv.symm.trans (hScore.symm.trans (hu.trans (hMemo n hn' hc)))
  · exact hPrivate n hn' hc

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedDispatchExtraMember_of_free_ports


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

/-- For a member of a chosen class the inherited columns are
removed from the finite score request. Every remaining lower
or upper port is an actual physical occurrence. -/
def printedMemberFreePorts {a : Ordinal.{u}} (q r : Rank a) (b : Bool)
    (free : ℕ→Prop) (A : Finset (PrintedRawPairSource (a:=a))) : Type (u+1) :=
  (↑(A.filter fun d=>d.side=b ∧ d.rank=q ∧ free d.index)) ⊕
    (↑(A.filter fun d=>d.side=b ∧ r.1+1=d.rank.1))

def printedMemberFreePort {a : Ordinal.{u}}
    (q r : Rank a) (h : q.1+1=r.1) (b : Bool) (free : ℕ→Prop)
    (A : Finset (PrintedRawPairSource (a:=a)))
    (pick : Rank a→ℕ→ℕ) (i : ℕ) : printedMemberFreePorts q r b free A→PrintedChartBitPort a
  | .inl d => ⟨b,q,r,h,i,pick q d.val.index⟩
  | .inr d => ⟨b,r,d.val.rank,(Finset.mem_filter.mp d.2).2.2,pick d.val.rank d.val.index,i⟩

/-- One common adapter for both kinds of existing class. The
data-free premise is only a choice of structural placement in
an already fixed class and does not assert any bit readout. -/
theorem printedExistingMember_free_port_trial
    {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {P : PairWindowSpec} {k : Rank a}
    {x : Bool→Diagram (printedDiagramSpec S)} {W : Bool→List (PrintedRawFiniteRead L S)}
    {A : Finset (PrintedRawPairSource (a:=a))}
    (F : Bool→RawReindexing (printedDiagramSpec S))
    (B : PrintedActualChartFiniteState P S k x F W A)
    (z : Bool→Diagram (printedDiagramSpec S)) (hz : P.PhysicalPairCompatible S k z)
    (hF : ∀ b r i,(F b).perm r i=i)
    (b : Bool) (q r : Rank a) (h : q.1+1=r.1) (J : ℕ)
    (allowed free : ℕ→Prop) (raw : ℕ→ℕ)
    (hExt : PrintedRoleTrialBase (S:=S) (P:=P) (k:=k)
      allowed (fun i=>printedMemberFreePort q r h b free A (B.pick b) (raw i)) x)
    (hPlace : ∀ i,allowed i→∃ G : TypedPairFinitePackets a,G.Includes B.packet ∧
      G.stableVertex P S k r b (raw i) J)
    (gap : PrintedWidthTwo (L:=L) a) :
    ∀ N : Finset ℕ, ∃ i,allowed i ∧ i∉N ∧
      (∀ n,(⟨b,q,n⟩ : PrintedRawPairSource)∈A → free n →
        occurrenceReadRaw P S k x (.bit b q r h (raw i) (B.pick b q n)) =
          occurrenceReadRaw P S k z (.bit b q r h J n)) ∧
      ∀ t ht,∀ p∈B.upperPorts z b r t ht J,
        occurrenceReadRaw P S k x (.bit b r t ht p.1 (raw i))=p.2 := by
  let target := printedMemberFreePort q r h b free A (fun _ j=>j) J
  have supp (s : Rank a) (m : ℕ) (hm : (⟨b,s,m⟩ : PrintedRawPairSource (a:=a))∈A) :
      B.packet.stableVertex P S k s b (B.pick b s m) m := by
    have hp := B.placed b s m hm
    rw [hF] at hp
    exact hp
  have hPros (i : ℕ) (hi : allowed i) :
      ∃ M : P.PhysicalPairMotion S k, ∀ d,
        (((printedMemberFreePort q r h b free A (B.pick b) (raw i)) d).move M).owner S P k=
          (target d).owner S P k := by
    obtain ⟨G,hGB,hG⟩ := hPlace i hi
    let M := G.installedMotion P S gap k
    have hNew : (M.side b).perm r (raw i)=J := hG G (fun _=>Finset.Subset.refl _)
    refine ⟨M,?_⟩
    intro d
    cases d with
    | inl d =>
      obtain ⟨hMem,hSide,hRank,_⟩ := Finset.mem_filter.mp d.2
      have hx : (⟨b,q,d.val.index⟩ : PrintedRawPairSource (a:=a))∈A := by
        rcases hd : d.val with ⟨side,rank,index⟩
        rw [hd] at hMem hSide hRank
        dsimp only at hSide hRank
        subst side; subst rank
        simpa only [hd] using hMem
      exact PrintedChartBitPort.physicalTrial_owner h M b (raw i) (B.pick b q d.val.index) J d.val.index
        hNew ((supp q d.val.index hx) G hGB)
    | inr d =>
      obtain ⟨hMem,hSide,hRank⟩ := Finset.mem_filter.mp d.2
      have hx : (⟨b,d.val.rank,d.val.index⟩ : PrintedRawPairSource (a:=a))∈A := by
        rcases hd : d.val with ⟨side,rank,index⟩
        rw [hd] at hMem hSide
        dsimp only at hSide
        subst side
        simpa only [hd] using hMem
      exact PrintedChartBitPort.physicalTrial_owner hRank M b (B.pick b d.val.rank d.val.index) (raw i)
        d.val.index J ((supp d.val.rank d.val.index hx) G hGB) hNew
  intro N
  obtain ⟨i,hi,hiN,hScore⟩ := printedActualRoleTrial_of_owner_motions allowed
    (fun i=>printedMemberFreePort q r h b free A (B.pick b) (raw i)) x hExt z hz target hPros N
  refine ⟨i,hi,hiN,?_,?_⟩
  · intro n hn hf
    exact hScore (.inl ⟨⟨b,q,n⟩,Finset.mem_filter.mpr ⟨hn,rfl,rfl,hf⟩⟩)
  · intro t ht u hu
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hu
    have hA := (PrintedActualChartFiniteState.mem_oldIndices b t n).mp (Finset.mem_toList.mp hn)
    exact hScore (.inr ⟨⟨b,t,n⟩,Finset.mem_filter.mpr ⟨hA,rfl,ht⟩⟩)

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedExistingMember_free_port_trial


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

def printedRawFirstMemberSlot {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k r : Rank a)
    (hr : r.1=k.1+1) (b : Bool) (w : (scheduleNode S r).physicalParent)
    (K : ActiveClassKind P.occurs b) (hb : (!(P.privatePart b))=false)
    (ic m : ℕ) : ℕ := (actualPairRankPosition S P k r b).symm
      (w,(printedChildAtFirst P k r b hr).symm
        ⟨K,ic,classMemberRaw K.1 (fun t=> !(P.privatePart t)) b K.2.2 hb m⟩)

def printedRawExtraMemberSlot {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k r : Rank a)
    (hr : r.1=k.1+2) (b : Bool) (hb : P.extra b=true)
    (w : (scheduleNode S r).physicalParent) (ic m : ℕ) : ℕ :=
  (actualPairRankPosition S P k r b).symm (w,(printedChildAtExtra P k r b hr hb).symm (ic,m))

/-- The existing first-class member, with the common-rank bits
using the true old class memo and the remaining bits requested
freely in that class. Only the finite member digit bank is avoided. -/
theorem printedDispatchFirstMember_from_owner_trial {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k r : Rank a)
    (hr : k.1+1=r.1) (gap : PrintedWidthTwo (L:=L) a)
    (x : Bool→Diagram (printedDiagramSpec S))
    (hx : P.PhysicalPairCompatible S k
      (fun b=>(printedIdReindexing (printedDiagramSpec S)).map (x b)))
    (W : Bool→List (PrintedRawFiniteRead L S)) (A : Finset (PrintedRawPairSource (a:=a)))
    (B : PrintedActualChartFiniteState P S k x (fun _=>printedIdReindexing (printedDiagramSpec S)) W A)
    (c : P.ExactPairChart S k)
    (hZ : ∀ b R,R∈W b→R.targetHolds (P.exactChartDiagram S k b c))
    (b : Bool) (hb : (!(P.privatePart b))=false)
    (w : (scheduleNode S r).physicalParent) (J u iC jC j : ℕ)
    (K : ActiveClassKind P.occurs b)
    (hFresh : (⟨b,r,J⟩ : PrintedRawPairSource)∉A)
    (hParent : ∀ p : ParentSpec r,(scheduleNode S r).parent=some p →
      B.packet.stableVertex P S k p.rank.1 b ((scheduleNode S r).physicalParentCode w) (p.parent J))
    (hJ : P.classDigitRaw S k r hr.symm b J =
      ⟨K,jC,classMemberRaw K.1 (fun t=> !(P.privatePart t)) b K.2.2 hb j⟩)
    (hClass : (iC,jC)∈(B.packet.firstClasses ((scheduleNode S r).physicalParentCode w) K.1).graph)
    (hTarget : j∉(B.packet.firstMembers b ((scheduleNode S r).physicalParentCode w) K.1 iC).range)
    (hMemoClass : P.firstClassKey S k r hr.symm b u=((scheduleNode S r).physicalParentCode w,K.1,iC))
    (hMemo : ∀ m, (⟨b,k,m⟩ : PrintedRawPairSource)∈A → P.splitCommonRaw S k b m →
      occurrenceReadRaw P S k x (.bit b k r hr u (B.pick b k m)) =
      occurrenceReadRaw P S k (fun d=>P.exactChartDiagram S k d c) (.bit b k r hr J m))
    (hOldPaths : ∀ c d hd l j n u m,
      (PrintedRawFiniteRead.path d hd l j n u m : PrintedRawFiniteRead L S)∈W c →
      (⟨c,d,j⟩ : PrintedRawPairSource)∈A →
      (⟨c,(scheduleLadder L d hd n).1,m⟩ : PrintedRawPairSource)∈A)
    (hExt : PrintedRoleTrialBase (S:=S) (P:=P) (k:=k)
      (fun i : ℕ=>i∉(B.packet.firstMembers b ((scheduleNode S r).physicalParentCode w) K.1 iC).domain)
      (fun i=>printedMemberFreePort k r hr b (fun j=>¬P.splitCommonRaw S k b j) A (B.pick b)
        (printedRawFirstMemberSlot S P k r hr.symm b w K hb iC i)) x) :
    ∃ C : PrintedActualChartFiniteState P S k x (fun _=>printedIdReindexing (printedDiagramSpec S)) W
      (A∪{⟨b,r,J⟩}),C.packet.Includes B.packet := by
  let p := (scheduleNode S r).physicalParentCode w
  let allowed := fun i : ℕ=>i∉(B.packet.firstMembers b p K.1 iC).domain
  let raw := printedRawFirstMemberSlot S P k r hr.symm b w K hb iC
  let z := fun d=>P.exactChartDiagram S k d c
  have hP (i : ℕ) : (actualPairRankPosition S P k r b (raw i)).1=w :=
    congrArg Prod.fst ((actualPairRankPosition S P k r b).apply_symm_apply _)
  have hCode (i : ℕ) : P.classDigitRaw S k r hr.symm b (raw i)=
      ⟨K,iC,classMemberRaw K.1 (fun t=> !(P.privatePart t)) b K.2.2 hb i⟩ := by
    let E := actualPairRankPosition S P k r b
    let C := printedChildAtFirst P k r b hr.symm
    let m : FirstSuccessorChildDigit P.occurs (fun t=> !(P.privatePart t)) b :=
      ⟨K,iC,classMemberRaw K.1 (fun t=> !(P.privatePart t)) b K.2.2 hb i⟩
    have hE : E (raw i)=(w,C.symm m) := E.apply_symm_apply _
    change C (E (raw i)).2=m
    rw [hE,Equiv.apply_symm_apply]
  have hPlace (i : ℕ) (hi : allowed i) :
      ∃ G : TypedPairFinitePackets a,G.Includes B.packet ∧ G.stableVertex P S k r b (raw i) J := by
    have hK : pairRawParentKey P S k r b (raw i)=p := congrArg (scheduleNode S r).physicalParentCode (hP i)
    have hp : ∀ a : ParentSpec r,(scheduleNode S r).parent=some a →
        B.packet.stableVertex P S k a.rank.1 b (a.parent (raw i)) (a.parent J) := by
      intro a ha
      rw [←actualPairRankPosition_parent S P k r b a (((printedDiagramAddressData S).nodeParent r).trans ha)
        (raw i),hP i]
      exact hParent a ha
    obtain ⟨G,hGB,_,hG⟩ := B.packet.installFirstMemberDemand B.finite
      P S k r hr.symm b (raw i) J hp K iC jC i j hb (hCode i) hJ (by rw [hK];exact hClass)
      (by dsimp only; rw [hK]; exact ⟨hi,hTarget⟩)
    exact ⟨G,hGB,hG⟩
  have hTrial := printedExistingMember_free_port_trial (fun _=>printedIdReindexing (printedDiagramSpec S))
    B z (P.rawPairCompatible_of_chart S k c) (fun _ _ _=>rfl) b k r hr J allowed
    (fun n=>¬P.splitCommonRaw S k b n) raw hExt hPlace gap
  apply printedDispatchFirstMember_of_free_ports S P k r hr gap x _ hx W A B c hZ b hb w J u iC jC j
    K hFresh hParent hJ hClass hTarget hMemoClass hMemo hOldPaths
  intro N
  obtain ⟨i,_,hi,hLower,hUpper⟩ := hTrial N
  exact ⟨raw i,i,hi,hP i,hCode i,hLower,hUpper⟩

/-- The switched inherited columns at k+2 are the two-sided
singleton lower points, not all raw points of the preceding rank. -/
theorem printedDispatchExtraMember_from_owner_trial {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k q r : Rank a)
    (hq : q.1=k.1+1) (hr : r.1=k.1+2) (h : q.1+1=r.1) (gap : PrintedWidthTwo (L:=L) a)
    (x : Bool→Diagram (printedDiagramSpec S))
    (hx : P.PhysicalPairCompatible S k
      (fun b=>(printedIdReindexing (printedDiagramSpec S)).map (x b)))
    (W : Bool→List (PrintedRawFiniteRead L S)) (A : Finset (PrintedRawPairSource (a:=a)))
    (B : PrintedActualChartFiniteState P S k x (fun _=>printedIdReindexing (printedDiagramSpec S)) W A)
    (c : P.ExactPairChart S k)
    (hZ : ∀ b R,R∈W b→R.targetHolds (P.exactChartDiagram S k b c))
    (b : Bool) (hb : P.extra b=true)
    (w : (scheduleNode S r).physicalParent) (J u iC jC j : ℕ)
    (hFresh : (⟨b,r,J⟩ : PrintedRawPairSource)∉A)
    (hParent : ∀ p : ParentSpec r,(scheduleNode S r).parent=some p →
      B.packet.stableVertex P S k p.rank.1 b ((scheduleNode S r).physicalParentCode w) (p.parent J))
    (hJ : P.extraDigitRaw S k r hr b hb J=(jC,j))
    (hClass : (iC,jC)∈(B.packet.extraClasses b ((scheduleNode S r).physicalParentCode w)).graph)
    (hTarget : j∉(B.packet.extraMembers b ((scheduleNode S r).physicalParentCode w) iC).range)
    (hMemoClass : P.extraClassKey S k r hr b hb u=((scheduleNode S r).physicalParentCode w,iC))
    (hMemo : ∀ m, (⟨b,q,m⟩ : PrintedRawPairSource)∈A →
      (P.classDigitRaw S k q hq b m).1.1=.twoSided →
      occurrenceReadRaw P S k x (.bit b q r h u (B.pick b q m)) =
      occurrenceReadRaw P S k (fun d=>P.exactChartDiagram S k d c) (.bit b q r h J m))
    (hOldPaths : ∀ c d hd l j n u m,
      (PrintedRawFiniteRead.path d hd l j n u m : PrintedRawFiniteRead L S)∈W c →
      (⟨c,d,j⟩ : PrintedRawPairSource)∈A →
      (⟨c,(scheduleLadder L d hd n).1,m⟩ : PrintedRawPairSource)∈A)
    (hExt : PrintedRoleTrialBase (S:=S) (P:=P) (k:=k)
      (fun i : ℕ=>i∉(B.packet.extraMembers b ((scheduleNode S r).physicalParentCode w) iC).domain)
      (fun i=>printedMemberFreePort q r h b (fun j=>(P.classDigitRaw S k q hq b j).1.1≠.twoSided)
        A (B.pick b) (printedRawExtraMemberSlot S P k r hr b hb w iC i)) x) :
    ∃ C : PrintedActualChartFiniteState P S k x (fun _=>printedIdReindexing (printedDiagramSpec S)) W
      (A∪{⟨b,r,J⟩}),C.packet.Includes B.packet := by
  let p := (scheduleNode S r).physicalParentCode w
  let allowed := fun i : ℕ=>i∉(B.packet.extraMembers b p iC).domain
  let raw := printedRawExtraMemberSlot S P k r hr b hb w iC
  let z := fun d=>P.exactChartDiagram S k d c
  have hP (i : ℕ) : (actualPairRankPosition S P k r b (raw i)).1=w :=
    congrArg Prod.fst ((actualPairRankPosition S P k r b).apply_symm_apply _)
  have hCode (i : ℕ) : P.extraDigitRaw S k r hr b hb (raw i)=(iC,i) := by
    let E := actualPairRankPosition S P k r b
    let C := printedChildAtExtra P k r b hr hb
    have hE : E (raw i)=(w,C.symm (iC,i)) := E.apply_symm_apply _
    change C (E (raw i)).2=(iC,i)
    rw [hE,Equiv.apply_symm_apply]
  have hPlace (i : ℕ) (hi : allowed i) :
      ∃ G : TypedPairFinitePackets a,G.Includes B.packet ∧ G.stableVertex P S k r b (raw i) J := by
    have hK : pairRawParentKey P S k r b (raw i)=p := congrArg (scheduleNode S r).physicalParentCode (hP i)
    have hp : ∀ a : ParentSpec r,(scheduleNode S r).parent=some a →
        B.packet.stableVertex P S k a.rank.1 b (a.parent (raw i)) (a.parent J) := by
      intro a ha
      rw [←actualPairRankPosition_parent S P k r b a (((printedDiagramAddressData S).nodeParent r).trans ha)
        (raw i),hP i]
      exact hParent a ha
    obtain ⟨G,hGB,_,hG⟩ := B.packet.installExtraMemberDemand B.finite
      P S k r hr b hb (raw i) J hp iC jC i j (hCode i) hJ (by rw [hK];exact hClass)
      (by dsimp only; rw [hK]; exact ⟨hi,hTarget⟩)
    exact ⟨G,hGB,hG⟩
  have hTrial := printedExistingMember_free_port_trial (fun _=>printedIdReindexing (printedDiagramSpec S))
    B z (P.rawPairCompatible_of_chart S k c) (fun _ _ _=>rfl) b q r h J allowed
    (fun n=>(P.classDigitRaw S k q hq b n).1.1≠.twoSided) raw hExt hPlace gap
  apply printedDispatchExtraMember_of_free_ports S P k q r hq hr h gap x _ hx W A B c hZ b hb w J u iC jC j
    hFresh hParent hJ hClass hTarget hMemoClass hMemo hOldPaths
  intro N
  obtain ⟨i,_,hi,hLower,hUpper⟩ := hTrial N
  exact ⟨raw i,i,hi,hP i,hCode i,hLower,hUpper⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedDispatchFirstMember_from_owner_trial
#print axioms InvariantsUniversality.Chapter4.Interval.printedDispatchExtraMember_from_owner_trial


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000

namespace PrintedPairedChronologicalBlueprint
open PrintedChartSlotDemand
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {P : PairWindowSpec} {k : Rank a} {x : Bool→Diagram (printedDiagramSpec S)}
    {B : TypedPairFinitePackets a} {U : Set (P.ExactPairChart S k)}

/-- Literal raw finite extension only at the two existing-class member
roles: inherited columns do not appear among the freely requested ports. -/
structure LiteralExistingClassTrials (T : PrintedPairedChronologicalBlueprint S P k x B U) : Prop where
  first : ∀ {n : ℕ} (C : T.Stage n) (r : Rank a) (hr : k.1+1=r.1)
    (b : Bool) (hb : (!(P.privatePart b))=false) (J : ℕ) (A : T.FirstMemberSetup C r hr b hb J),
    PrintedRoleTrialBase (S:=S) (P:=P) (k:=k)
      (fun i : ℕ=>i∉(C.packet.firstMembers b ((scheduleNode S r).physicalParentCode
        (T.sourceParent C b r J)) A.K.1 A.iC).domain)
      (fun i=>printedMemberFreePort k r hr b (fun j=>¬P.splitCommonRaw S k b j)
        (T.active n) (C.pick b)
        (printedRawFirstMemberSlot S P k r hr.symm b (T.sourceParent C b r J) A.K hb A.iC i)) x
  extra : ∀ {n : ℕ} (C : T.Stage n) (q r : Rank a)
    (hq : q.1=k.1+1) (hr : r.1=k.1+2) (h : q.1+1=r.1) (b : Bool) (hb : P.extra b=true)
    (J : ℕ) (A : T.ExtraMemberSetup C q r hq hr h b hb J),
    PrintedRoleTrialBase (S:=S) (P:=P) (k:=k)
      (fun i : ℕ=>i∉(C.packet.extraMembers b ((scheduleNode S r).physicalParentCode
        (T.sourceParent C b r J)) A.iC).domain)
      (fun i=>printedMemberFreePort q r h b (fun j=>(P.classDigitRaw S k q hq b j).1.1≠.twoSided)
        (T.active n) (C.pick b) (printedRawExtraMemberSlot S P k r hr b hb (T.sourceParent C b r J) A.iC i)) x

private def carryMemberPacket {A E : Finset (PrintedRawPairSource (a:=a))}
    {W : Bool→List (PrintedRawFiniteRead L S)} (h : A=E)
    (D : PrintedActualChartFiniteState P S k x (fun _=>printedIdReindexing (printedDiagramSpec S)) W A) :
    PrintedActualChartFiniteState P S k x (fun _=>printedIdReindexing (printedDiagramSpec S)) W E := h ▸ D

private theorem carryMemberPacket_packet {A E : Finset (PrintedRawPairSource (a:=a))}
    {W : Bool→List (PrintedRawFiniteRead L S)} (h : A=E)
    (D : PrintedActualChartFiniteState P S k x (fun _=>printedIdReindexing (printedDiagramSpec S)) W A) :
    (carryMemberPacket h D).packet=D.packet := by subst E; rfl

theorem existingClassVertexActions_of_literalTrials (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (gap : PrintedWidthTwo (L:=L) a) (hx : P.PhysicalPairCompatible S k x)
    (trial : T.LiteralExistingClassTrials) :
    T.ExistingClassVertexActions := by
  have hx' : P.PhysicalPairCompatible S k
      (fun b=>(printedIdReindexing (printedDiagramSpec S)).map (x b)) := by
    simpa only [printedIdReindexing_map] using hx
  constructor
  · intro n C M hClean d hd hFresh hr hb hN hFiber
    rcases d with ⟨b,r,J⟩
    change r.1=k.1+1 at hr
    change P.privatePart b=true at hb
    have hB : (!(P.privatePart b))=false := by simp [hb]
    change T.order.get n=principal S P k ⟨b,r,J⟩ at hN
    have hRank : (T.order.get n).rank=r := (congrArg rank hN).trans (principal_rank S P k _)
    have hV : T.order.get n=.vertex r (P.vertexOwner S k r b J) := by
      rw [hN,principal,dite_eq_right (fun h=>Bool.false_ne_true (hB.symm.trans h.2))]
    obtain ⟨A⟩ := T.firstMemberSetup n C M gap hx r hr.symm b hB J hd hV
    let w := T.sourceParent C b r J
    obtain ⟨D,hD⟩ := printedDispatchFirstMember_from_owner_trial
      S P k r hr.symm gap x hx' T.W (T.active n.1) C T.center T.centerReads b hB w J
      (T.sourceIndex C b r J) A.iC A.jC A.j A.K hFresh
      (T.sourceParent_held n C b r J hd hRank) A.exactTarget A.installedClass
      (A.target_fresh T C hClean r hr.symm b hB J hFresh) A.sourceKey A.scores
      (T.active_path_rungs n.1) (trial.first C r hr.symm b hB J A)
    have he := hFiber.trans (congrArg (T.active n.1 ∪ ·)
      (T.vertex_fiber_single ⟨b,r,J⟩ hd (fun _ h=>PrintedRawPairSource.sameOwner_atFirst_eq S P k hr h)))
    have hEq := carryMemberPacket_packet he.symm D
    exact ⟨carryMemberPacket he.symm D,by rwa [hEq]⟩
  · intro n C M hClean d hd hFresh hr hB hN hFiber
    rcases d with ⟨b,r,J⟩
    change r.1=k.1+2 at hr
    change P.extra b=true at hB
    have hlt : k.1+1<r.1 := by rw [hr,←one_add_one_eq_two,←add_assoc]; exact lt_add_one _
    let q : Rank a := ⟨k.1+1,hlt.trans r.2⟩
    have hq : q.1=k.1+1 := rfl
    have h : q.1+1=r.1 := by rw [hq,hr,add_assoc,one_add_one_eq_two]
    have hRank : (T.order.get n).rank=r := (congrArg rank hN).trans (principal_rank S P k _)
    have hV : T.order.get n=.vertex r (P.vertexOwner S k r b J) := by
      rw [hN,principal,dite_eq_right (fun h=>hlt.ne h.1.symm)]
    obtain ⟨A⟩ := T.extraMemberSetup n C M gap hx q r hq hr h b hB J hd hV
    let w := T.sourceParent C b r J
    obtain ⟨D,hD⟩ := printedDispatchExtraMember_from_owner_trial
      S P k q r hq hr h gap x hx' T.W (T.active n.1) C T.center T.centerReads b hB w J
      (T.sourceIndex C b r J) A.iC A.jC A.j hFresh
      (T.sourceParent_held n C b r J hd hRank) A.exactTarget A.installedClass
      (A.target_fresh T C hClean q r hq hr h b hB J hFresh) A.sourceKey A.scores
      (T.active_path_rungs n.1) (trial.extra C q r hq hr h b hB J A)
    have hk : k.1<r.1 := (lt_add_one k.1).trans hlt
    have he := hFiber.trans (congrArg (T.active n.1 ∪ ·)
      (T.vertex_fiber_single ⟨b,r,J⟩ hd
        (fun e he=>PrintedRawPairSource.sameOwner_above_eq S P k _ e hk he)))
    have hEq := carryMemberPacket_packet he.symm D
    exact ⟨carryMemberPacket he.symm D,by rwa [hEq]⟩

end PrintedPairedChronologicalBlueprint
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPairedChronologicalBlueprint.existingClassVertexActions_of_literalTrials
