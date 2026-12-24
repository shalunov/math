import IUPrintedPairedCleanOriginsStock

universe u

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

namespace PrintedPairedChronologicalBlueprint
open PrintedChartSlotDemand
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {P : PairWindowSpec} {k : Rank a} {x : Bool→Diagram (printedDiagramSpec S)}
    {B : TypedPairFinitePackets a} {U : Set (P.ExactPairChart S k)}

def KnownFirst (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (n : ℕ) (r : Rank a) (hr : r.1=k.1+1) (key : PrintedFirstClassKey) : Prop :=
  (∃ s v,(⟨s,r,v⟩ : PrintedRawPairSource)∈T.active n ∧ P.firstClassKey S k r hr s v=key) ∨
    firedBefore T.order n (.first r key)

def KnownExtra (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (n : ℕ) (r : Rank a) (hr : r.1=k.1+2) (b : Bool) (hb : P.extra b=true)
    (key : PrintedExtraClassKey) : Prop :=
  (∃ v,(⟨b,r,v⟩ : PrintedRawPairSource)∈T.active n ∧ P.extraClassKey S k r hr b hb v=key) ∨
    firedBefore T.order n (.extra r b key)

/-- Every *recorded* class has either an actual held target representative
or an earlier virtual action with its complete physical class key. -/
structure ClassProvenance (T : PrintedPairedChronologicalBlueprint S P k x B U)
    {n : ℕ} (C : T.Stage n) : Prop where
  first : ∀ (r : Rank a) (hr : r.1=k.1+1) (b : Bool) (u t : ℕ),
    ((P.firstClassKey S k r hr b u).2.2,t)∈
      (C.packet.firstClasses (pairRawParentKey P S k r b u) (P.firstClassKey S k r hr b u).2.1).graph →
    T.KnownFirst n r hr (P.firstClassKey S k r hr b ((C.packet.installedReindex P S k b).perm r u))
  extra : ∀ (r : Rank a) (hr : r.1=k.1+2) (b : Bool) (hb : P.extra b=true) (u t : ℕ),
    ((P.extraClassKey S k r hr b hb u).2,t)∈(C.packet.extraClasses b (pairRawParentKey P S k r b u)).graph →
    T.KnownExtra n r hr b hb (P.extraClassKey S k r hr b hb ((C.packet.installedReindex P S k b).perm r u))

theorem ClassProvenance.zero (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (C : T.Stage 0) (h : PrintedRepresentedClassFacts S P k C.packet T.A) :
    T.ClassProvenance C := by
  constructor
  · intro r hr b u t ht
    obtain ⟨s,v,hv,hKey⟩ := h.first r hr b u t ht
    exact Or.inl ⟨s,v,T.active_zero.symm ▸ hv,hKey⟩
  · intro r hr b hb u t ht
    obtain ⟨v,hv,hKey⟩ := h.extra r hr b hb u t ht
    exact Or.inl ⟨v,T.active_zero.symm ▸ hv,hKey⟩

theorem knownFirst_advance (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (gap : PrintedWidthTwo (L:=L) a) (n : Fin T.order.length)
    (C : T.Stage n.1) (D : T.Stage (n.1+1)) (hDC : D.packet.Includes C.packet)
    (R : T.Registry C) (r : Rank a) (hr : r.1=k.1+1) (b : Bool) (u : ℕ)
    (h : T.KnownFirst n.1 r hr (P.firstClassKey S k r hr b ((C.packet.installedReindex P S k b).perm r u))) :
    T.KnownFirst (n.1+1) r hr (P.firstClassKey S k r hr b ((D.packet.installedReindex P S k b).perm r u)) := by
  rcases h with ⟨s,v,hv,hEq⟩|hF
  · have hp := C.placed s r v hv C.packet (fun _=>Finset.Subset.refl _)
    change (C.packet.installedReindex P S k s).perm r (C.pick s r v)=v at hp
    have hs : P.firstClassKey S k r hr s (C.pick s r v)=P.firstClassKey S k r hr b u :=
      (C.packet.firstKey_iff P S gap k r hr s b (C.pick s r v) u).1 (by rwa [hp])
    have ht := (D.packet.firstKey_iff P S gap k r hr s b (C.pick s r v) u).2 hs
    have hPlace := C.placed s r v hv D.packet hDC
    change (D.packet.installedReindex P S k s).perm r (C.pick s r v)=v at hPlace
    rw [hPlace] at ht
    exact Or.inl ⟨s,v,placedThrough_step_mono S P k T.R T.A T.order n.1 n.2 hv,ht⟩
  · obtain ⟨M⟩ := R.first r _ hF
    have hs : P.firstClassKey S k r hr M.s M.i=P.firstClassKey S k r hr b u :=
      (C.packet.firstKey_iff P S gap k r hr M.s b M.i u).1 (M.held C.packet (fun _=>Finset.Subset.refl _))
    have he := (D.packet.firstKey_iff P S gap k r hr M.s b M.i u).2 hs
    rw [M.held D.packet hDC] at he
    exact Or.inr ((firedBefore_succ n.2 _).2 (Or.inl (he ▸ hF)))

theorem knownExtra_advance (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (gap : PrintedWidthTwo (L:=L) a) (n : Fin T.order.length)
    (C : T.Stage n.1) (D : T.Stage (n.1+1)) (hDC : D.packet.Includes C.packet)
    (R : T.Registry C) (r : Rank a) (hr : r.1=k.1+2) (b : Bool) (hb : P.extra b=true) (u : ℕ)
    (h : T.KnownExtra n.1 r hr b hb
      (P.extraClassKey S k r hr b hb ((C.packet.installedReindex P S k b).perm r u))) :
    T.KnownExtra (n.1+1) r hr b hb (P.extraClassKey S k r hr b hb ((D.packet.installedReindex P S k b).perm r u)) := by
  rcases h with ⟨v,hv,hEq⟩|hF
  · have hp := C.placed b r v hv C.packet (fun _=>Finset.Subset.refl _)
    change (C.packet.installedReindex P S k b).perm r (C.pick b r v)=v at hp
    have hs : P.extraClassKey S k r hr b hb (C.pick b r v)=P.extraClassKey S k r hr b hb u :=
      (C.packet.extraKey_iff P S gap k r hr b hb (C.pick b r v) u).1 (by rwa [hp])
    have ht := (D.packet.extraKey_iff P S gap k r hr b hb (C.pick b r v) u).2 hs
    have hPlace := C.placed b r v hv D.packet hDC
    change (D.packet.installedReindex P S k b).perm r (C.pick b r v)=v at hPlace
    rw [hPlace] at ht
    exact Or.inl ⟨v,placedThrough_step_mono S P k T.R T.A T.order n.1 n.2 hv,ht⟩
  · obtain ⟨M⟩ := R.extra r b _ hF
    have hs : P.extraClassKey S k r hr b hb M.i=P.extraClassKey S k r hr b hb u :=
      (C.packet.extraKey_iff P S gap k r hr b hb M.i u).1 (M.held C.packet (fun _=>Finset.Subset.refl _))
    have he := (D.packet.extraKey_iff P S gap k r hr b hb M.i u).2 hs
    rw [M.held D.packet hDC] at he
    exact Or.inr ((firedBefore_succ n.2 _).2 (Or.inl (he ▸ hF)))

end PrintedPairedChronologicalBlueprint
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPairedChronologicalBlueprint.knownFirst_advance
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPairedChronologicalBlueprint.knownExtra_advance


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 1850000

namespace PrintedPairedChronologicalBlueprint
open PrintedChartSlotDemand
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {P : PairWindowSpec} {k : Rank a} {x : Bool→Diagram (printedDiagramSpec S)}
    {B : TypedPairFinitePackets a} {U : Set (P.ExactPairChart S k)}

/-- All nonclass actions may discard the donor's irrelevant packet facts.
Every retained new class fact is supported by one actual selected row. This
lemma therefore needs no assumption about how a donor obtained its packet. -/
theorem trimVertex_reachable (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (gap : PrintedWidthTwo (L:=L) a) (n : Fin T.order.length) (C : T.Stage n.1)
    (hC : C.Clean) (reg : T.Registry C) (origin : T.ClassProvenance C)
    (D : T.Stage (n.1+1)) (hDC : D.packet.Includes C.packet) :
    ∃ E : T.Stage (n.1+1),E.packet.Includes C.packet ∧ E.Clean ∧ T.ClassProvenance E := by
  obtain ⟨hO,hS,hP⟩ := T.active_closed (n.1+1)
  let R := T.active (n.1+1)
  let Q := R.toList.map D.pickedSource
  have hOld : ∀ d∈C.packet.realRawAnchors S P k C.finite,
      d.motionImage (D.packet.installedReindex P S k)∈R := by
    intro d hd
    rw [C.image_eq_on_held D hDC d (hC d hd)]
    exact placedThrough_step_mono S P k T.R T.A T.order n.1 n.2 (hC d hd)
  obtain ⟨E,hE,hPick,hClean,hFacts⟩ := D.trimClean gap C.packet hDC C.finite hOld hO hS hP
  have hRow (d : PrintedRawPairSource (a:=a)) (hd : d∈Q) :
      d.motionImage (E.packet.installedReindex P S k)∈R := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
    have he' := Finset.mem_toList.mp he
    have eq : D.pickedSource e=E.pickedSource e := by simp only [PrintedActualChartFiniteState.pickedSource,hPick]
    rw [eq,E.installed_pickedSource e he']
    exact he'
  refine ⟨E,hE,hClean,⟨?_,?_⟩⟩
  · intro r hr b u t h
    let K := P.firstClassKey S k r hr b u
    let p := pairRawParentKey P S k r b u
    let f : PrintedLocalMatchCell a × ℕ × ℕ := (.firstClass p K.2.1,K.2.2,t)
    by_cases hOld : f∈C.packet.facts
    · exact T.knownFirst_advance gap n C E hE reg r hr b u (origin.first r hr b u t hOld)
    have hf : f∈E.packet.facts := h
    obtain ⟨d,hd,hR,he,_⟩ := TypedPairFinitePackets.newFrozenFirstClass_has_actualRow S P k
      C.packet D.packet E.packet Q hFacts p K.2.1 K.2.2 t hf hOld
    have hRank : d.rank=r := Subtype.ext (hR.trans hr.symm)
    rcases d with ⟨s,r',i⟩
    change r'=r at hRank
    subst r'
    have hSrc : P.firstClassKey S k r hr s i=K := he
    refine Or.inl ⟨s,(E.packet.installedReindex P S k s).perm r i,hRow ⟨s,r,i⟩ hd,?_⟩
    exact (E.packet.firstKey_iff P S gap k r hr s b i u).2 hSrc
  · intro r hr b hb u t h
    let K := P.extraClassKey S k r hr b hb u
    let p := pairRawParentKey P S k r b u
    let f : PrintedLocalMatchCell a × ℕ × ℕ := (.extraClass b p,K.2,t)
    by_cases hOld : f∈C.packet.facts
    · exact T.knownExtra_advance gap n C E hE reg r hr b hb u (origin.extra r hr b hb u t hOld)
    have hf : f∈E.packet.facts := h
    obtain ⟨d,hd,hR,heB,heS,he,_⟩ := TypedPairFinitePackets.newFrozenExtraClass_has_actualRow S P k
      C.packet D.packet E.packet Q hFacts b p K.2 t hf hOld
    have hRank : d.rank=r := Subtype.ext (hR.trans hr.symm)
    rcases d with ⟨s,r',i⟩
    change s=b at heS
    change r'=r at hRank
    subst s
    subst r'
    have hSrc : P.extraClassKey S k r hr b hb i=K := he
    refine Or.inl ⟨(E.packet.installedReindex P S k b).perm r i,hRow ⟨b,r,i⟩ hd,?_⟩
    exact (E.packet.extraKey_iff P S gap k r hr b hb i u).2 hSrc

end PrintedPairedChronologicalBlueprint
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPairedChronologicalBlueprint.trimVertex_reachable


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

namespace PrintedPairedChronologicalBlueprint
open PrintedChartSlotDemand
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {P : PairWindowSpec} {k : Rank a} {x : Bool→Diagram (printedDiagramSpec S)}
    {B : TypedPairFinitePackets a} {U : Set (P.ExactPairChart S k)}

theorem not_fired_current (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (n : Fin T.order.length) (q : PrintedChartSlotDemand a) (hq : T.order.get n=q) :
    ¬firedBefore T.order n.1 q := by
  rintro ⟨i,hi,hI⟩
  have h := T.nodup.injective_get (hI.trans hq.symm)
  subst i
  exact (Nat.lt_irrefl _) hi

theorem firstRange_real_at_its_action (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (n : Fin T.order.length) (C : T.Stage n.1) (origin : T.ClassProvenance C)
    (r : Rank a) (hr : r.1=k.1+1) (key : PrintedFirstClassKey) (hN : T.order.get n=.first r key)
    (b : Bool) (J : ℕ) (hKey : P.firstClassKey S k r hr b J=key)
    (hOk : key.2.2∈(C.packet.firstClasses
      ((scheduleNode S r).physicalParentCode (T.sourceParent C b r J)) key.2.1).range) :
    ∃ s v,(⟨s,r,v⟩ : PrintedRawPairSource)∈T.active n.1 ∧ P.firstClassKey S k r hr s v=key := by
  let u := T.sourceIndex C b r J
  have hInv : (C.packet.installedReindex P S k b).perm r u=J := Equiv.apply_symm_apply _ _
  have hRead := C.packet.first_read P S k r hr b u
  rw [hInv] at hRead
  have hK : (P.firstClassKey S k r hr b u).2.1=key.2.1 :=
    (congrArg (fun z : FirstSuccessorChildDigit P.occurs (fun t=> !(P.privatePart t)) b=>z.1.1) hRead).symm.trans
      (congrArg (fun z : PrintedFirstClassKey=>z.2.1) hKey)
  let G := C.packet.firstClasses (pairRawParentKey P S k r b u) (P.firstClassKey S k r hr b u).2.1
  let j := (P.firstClassKey S k r hr b u).2.2
  have hPerm : G.perm j=key.2.2 :=
    (congrArg (fun z : FirstSuccessorChildDigit P.occurs (fun t=> !(P.privatePart t)) b=>z.2.1) hRead).symm.trans
      (congrArg (fun z : PrintedFirstClassKey=>z.2.2) hKey)
  have hRange : key.2.2∈G.range := by
    change key.2.2∈(C.packet.firstClasses ((scheduleNode S r).physicalParentCode
      (T.sourceParent C b r J)) (P.firstClassKey S k r hr b u).2.1).range
    rwa [hK]
  obtain ⟨⟨i,t⟩,ht,e⟩ := Finset.mem_image.mp hRange
  change t=key.2.2 at e
  subst t
  have hi : i=j := G.perm.injective ((G.perm_matches ht).trans hPerm.symm)
  subst i
  have H := origin.first r hr b u _ ht
  rw [hInv,hKey] at H
  exact H.elim id (fun e=>(T.not_fired_current n _ hN e).elim)

theorem extraRange_real_at_its_action (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (n : Fin T.order.length) (C : T.Stage n.1) (origin : T.ClassProvenance C)
    (r : Rank a) (hr : r.1=k.1+2) (b : Bool) (hb : P.extra b=true)
    (key : PrintedExtraClassKey) (hN : T.order.get n=.extra r b key)
    (J : ℕ) (hKey : P.extraClassKey S k r hr b hb J=key)
    (hOk : key.2∈(C.packet.extraClasses b
      ((scheduleNode S r).physicalParentCode (T.sourceParent C b r J))).range) :
    ∃ v,(⟨b,r,v⟩ : PrintedRawPairSource)∈T.active n.1 ∧ P.extraClassKey S k r hr b hb v=key := by
  let u := T.sourceIndex C b r J
  have hInv : (C.packet.installedReindex P S k b).perm r u=J := Equiv.apply_symm_apply _ _
  have hRead := C.packet.extra_read P S k r hr b hb u
  rw [hInv] at hRead
  let G := C.packet.extraClasses b (pairRawParentKey P S k r b u)
  let j := (P.extraClassKey S k r hr b hb u).2
  have hPerm : G.perm j=key.2 := (congrArg Prod.fst hRead).symm.trans (congrArg Prod.snd hKey)
  obtain ⟨⟨i,t⟩,ht,e⟩ := Finset.mem_image.mp hOk
  change t=key.2 at e
  subst t
  have hi : i=j := G.perm.injective ((G.perm_matches ht).trans hPerm.symm)
  subst i
  have H := origin.extra r hr b hb u _ ht
  rw [hInv,hKey] at H
  exact H.elim id (fun e=>(T.not_fired_current n _ hN e).elim)

theorem first_freshSingleton_target (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (n : Fin T.order.length) (C : T.Stage n.1)
    (r : Rank a) (hr : r.1=k.1+1) (b : Bool) (J : ℕ)
    (hFresh : (P.firstClassKey S k r hr b J).2.2∉(C.packet.firstClasses
      ((scheduleNode S r).physicalParentCode (T.sourceParent C b r J))
        (P.firstClassKey S k r hr b J).2.1).range) :
    (⟨b,r,J⟩ : PrintedRawPairSource)∉T.active n.1 := by
  intro hd
  let u := T.sourceIndex C b r J
  have hu : C.pick b r J=u := by
    apply ((C.packet.installedReindex P S k b).perm r).injective
    rw [show (C.packet.installedReindex P S k b).perm r u=J from Equiv.apply_symm_apply _ _]
    exact ((C.placed b r J hd) C.packet (fun _=>Finset.Subset.refl _))
  have hHeld : C.packet.stableFirstClass P S k r hr b u (P.firstClassKey S k r hr b J) := by
    intro D hDC
    have hp := C.placed b r J hd D hDC
    change (D.installedReindex P S k b).perm r (C.pick b r J)=J at hp
    rw [hu] at hp
    rw [hp]
  have hG := C.packet.stableFirstClass_graph P S k r hr b u _ hHeld
  have hInv : (C.packet.installedReindex P S k b).perm r u=J := Equiv.apply_symm_apply _ _
  have hRead := C.packet.first_read P S k r hr b u
  rw [hInv] at hRead
  have hK : (P.firstClassKey S k r hr b u).2.1=(P.firstClassKey S k r hr b J).2.1 :=
    (congrArg (fun z : FirstSuccessorChildDigit P.occurs (fun t=> !(P.privatePart t)) b=>z.1.1) hRead).symm
  rw [hK] at hG
  exact hFresh (Finset.mem_image.mpr ⟨_,hG,rfl⟩)

end PrintedPairedChronologicalBlueprint
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPairedChronologicalBlueprint.firstRange_real_at_its_action
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPairedChronologicalBlueprint.extraRange_real_at_its_action


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 1450000

namespace PrintedPairedChronologicalBlueprint
open PrintedChartSlotDemand
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {P : PairWindowSpec} {k : Rank a} {x : Bool→Diagram (printedDiagramSpec S)}
    {B : TypedPairFinitePackets a} {U : Set (P.ExactPairChart S k)}

theorem currentFirstCarrier (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (n : Fin T.order.length) (r : Rank a) (key : PrintedFirstClassKey) (hN : T.order.get n=.first r key) :
    ∃ hr : r.1=k.1+1, ∃ b J,(⟨b,r,J⟩ : PrintedRawPairSource)∈T.R ∧
      P.firstClassKey S k r hr b J=key ∧
      T.R.filter (fun d=>principal S P k d=.first r key)=
        if (!(P.privatePart b))=true then {⟨b,r,J⟩} else ∅ := by
  have hm : .first r key∈T.order := List.mem_iff_get.mpr ⟨n,hN⟩
  obtain ⟨d,hd,hD⟩ := (T.orderMem _).1 hm
  obtain ⟨hr,hr',_⟩ := (first_mem_demands_iff S P k r key d).1 hD
  have hR : r.1=k.1+1 := hr' ▸ hr
  obtain ⟨b,J,hJ,hKey,hFiber⟩ :=
    canonicalFirstFiber S P k r hR T.R T.singletonClosed key ⟨d,hd,hD⟩
  exact ⟨hR,b,J,hJ,hKey,hFiber⟩

theorem currentExtraCarrier (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (n : Fin T.order.length) (r : Rank a) (b : Bool) (key : PrintedExtraClassKey)
    (hN : T.order.get n=.extra r b key) :
    ∃ hr : r.1=k.1+2, ∃ hb : P.extra b=true, ∃ J,
      (⟨b,r,J⟩ : PrintedRawPairSource)∈T.R ∧ P.extraClassKey S k r hr b hb J=key := by
  have hm : .extra r b key∈T.order := List.mem_iff_get.mpr ⟨n,hN⟩
  obtain ⟨d,hd,hD⟩ := (T.orderMem _).1 hm
  unfold demands at hD
  rcases List.mem_cons.mp hD with h|h
  · exact (principal_ne_extra S P k r d b key h.symm).elim
  · split at h
    · have e := List.mem_singleton.mp h
      cases e
    · split at h
      · rename_i hh hh'
        have e := List.mem_singleton.mp h
        obtain ⟨er,es,ek⟩ := extra.inj e
        rcases d with ⟨s,q,J⟩
        change r=q at er
        change b=s at es
        subst q
        subst s
        exact ⟨hh'.1,hh'.2,J,hd,ek.symm⟩
      · exact (List.not_mem_nil h).elim

theorem clean_of_insertFact (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (n : Fin T.order.length) (C : T.Stage n.1) (D : T.Stage (n.1+1))
    (hC : C.Clean) (hDC : D.packet.Includes C.packet)
    (f : PrintedLocalMatchCell a × ℕ × ℕ)
    (hFacts : D.packet.facts=insert f C.packet.facts)
    (good : ∀ d∈f.1.realAnchors S P k f.2.1,
      d.motionImage (D.packet.installedReindex P S k)∈T.active (n.1+1)) :
    D.Clean := by
  intro d hd
  obtain ⟨q,i,j,hG,hR⟩ := (D.packet.realRawAnchors_iff S P k D.finite d).mp hd
  have hF : (q,i,j)∈D.packet.facts := hG
  rw [hFacts] at hF
  rcases hF with h|h
  · exact good d (h ▸ hR)
  · have hC' := C.packet.realRawAnchors_of_fact S P k C.finite q i j d h hR
    have hA := hC d hC'
    rw [C.image_eq_on_held D hDC d hA]
    exact placedThrough_step_mono S P k T.R T.A T.order n.1 n.2 hA

theorem classProvenance_of_insertFact (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (gap : PrintedWidthTwo (L:=L) a) (n : Fin T.order.length) (C : T.Stage n.1) (D : T.Stage (n.1+1))
    (reg : T.Registry C) (origins : T.ClassProvenance C) (hDC : D.packet.Includes C.packet)
    (f : PrintedLocalMatchCell a × ℕ × ℕ) (hFacts : D.packet.facts=insert f C.packet.facts)
    (newFirst : ∀ (r : Rank a) (hr : r.1=k.1+1) (b : Bool) (u t : ℕ),
      (PrintedLocalMatchCell.firstClass (pairRawParentKey P S k r b u)
        (P.firstClassKey S k r hr b u).2.1,(P.firstClassKey S k r hr b u).2.2,t)=f →
      T.KnownFirst (n.1+1) r hr (P.firstClassKey S k r hr b ((D.packet.installedReindex P S k b).perm r u)))
    (newExtra : ∀ (r : Rank a) (hr : r.1=k.1+2) (b : Bool) (hb : P.extra b=true) (u t : ℕ),
      (PrintedLocalMatchCell.extraClass b (pairRawParentKey P S k r b u),
        (P.extraClassKey S k r hr b hb u).2,t)=f →
      T.KnownExtra (n.1+1) r hr b hb (P.extraClassKey S k r hr b hb ((D.packet.installedReindex P S k b).perm r u))) :
    T.ClassProvenance D := by
  constructor
  · intro r hr b u t h
    let key := P.firstClassKey S k r hr b u
    have hF : (PrintedLocalMatchCell.firstClass (pairRawParentKey P S k r b u) key.2.1,key.2.2,t)∈D.packet.facts := h
    rw [hFacts] at hF
    rcases hF with hNew|hOld
    · exact newFirst r hr b u t hNew
    · exact T.knownFirst_advance gap n C D hDC reg r hr b u (origins.first r hr b u t hOld)
  · intro r hr b hb u t h
    let key := P.extraClassKey S k r hr b hb u
    have hF : (PrintedLocalMatchCell.extraClass b (pairRawParentKey P S k r b u),key.2,t)∈D.packet.facts := h
    rw [hFacts] at hF
    rcases hF with hNew|hOld
    · exact newExtra r hr b hb u t hNew
    · exact T.knownExtra_advance gap n C D hDC reg r hr b hb u (origins.extra r hr b hb u t hOld)

end PrintedPairedChronologicalBlueprint
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPairedChronologicalBlueprint.classProvenance_of_insertFact

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000

namespace PrintedPairedChronologicalBlueprint
open PrintedChartSlotDemand
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {P : PairWindowSpec} {k : Rank a} {x : Bool→Diagram (printedDiagramSpec S)}
    {B : TypedPairFinitePackets a} {U : Set (P.ExactPairChart S k)}

private def castRoster {D E : Finset (PrintedRawPairSource (a:=a))}
    {W : Bool→List (PrintedRawFiniteRead L S)}
    (h : D=E)
    (C : PrintedActualChartFiniteState P S k x (fun _=>printedIdReindexing (printedDiagramSpec S)) W D) :
    PrintedActualChartFiniteState P S k x (fun _=>printedIdReindexing (printedDiagramSpec S)) W E := h ▸ C

private theorem castRoster_packet {D E : Finset (PrintedRawPairSource (a:=a))}
    {W : Bool→List (PrintedRawFiniteRead L S)} (h : D=E)
    (C : PrintedActualChartFiniteState P S k x (fun _=>printedIdReindexing (printedDiagramSpec S)) W D) :
    (castRoster h C).packet=C.packet := by subst E; rfl

/-- A fresh first-class action, once its actual finite local trial is
available. The physical action contains the exact singleton fiber, if any. -/
theorem stage_newFirstWithHeld (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (n : Fin T.order.length) (C : T.Stage n.1) (gap : PrintedWidthTwo (L:=L) a)
    (r : Rank a) (hr : k.1+1=r.1) (key : PrintedFirstClassKey)
    (hN : T.order.get n=.first r key)
    (b : Bool) (J : ℕ) (hJ : (⟨b,r,J⟩ : PrintedRawPairSource)∈T.R)
    (hKey : P.firstClassKey S k r hr.symm b J=key)
    (hFiber : T.R.filter (fun d=>principal S P k d=.first r key)=
      if (!(P.privatePart b))=true then {⟨b,r,J⟩} else ∅)
    (hFresh : (!(P.privatePart b))=true → (⟨b,r,J⟩ : PrintedRawPairSource)∉T.active n.1)
    (hTarget : (P.firstClassKey S k r hr.symm b J).2.2∉
      (C.packet.firstClasses ((scheduleNode S r).physicalParentCode (T.sourceParent C b r J))
        (P.firstClassKey S k r hr.symm b J).2.1).range)
    (hExt : let K := (P.classDigitRaw S k r hr.symm b J).1
      PrintedRoleTrialBase (S:=S) (P:=P) (k:=k)
        (fun i : ℕ=>i∉(C.packet.firstClasses ((scheduleNode S r).physicalParentCode (T.sourceParent C b r J)) K.1).domain)
        (fun i=>printedFirstClassPort S P k r hr b (T.active n.1) (C.pick b)
          (printedRawFirstClassSlot S P k r hr.symm b (T.sourceParent C b r J) K i)) x) :
    ∃ (i : ℕ) (D : T.Stage (n.1+1)), D.packet.Includes C.packet ∧
      D.packet.facts=insert (PrintedLocalMatchCell.firstClass
        (pairRawParentKey P S k r b i) (P.firstClassKey S k r hr.symm b i).2.1,
        (P.firstClassKey S k r hr.symm b i).2.2,
        (P.firstClassKey S k r hr.symm b J).2.2) C.packet.facts ∧
      D.packet.stableFirstClass P S k r hr.symm b i key ∧ Nonempty (T.FirstMemo D r key) := by
  let K := (P.classDigitRaw S k r hr.symm b J).1
  let w := T.sourceParent C b r J
  let R : Finset (PrintedRawPairSource (a:=a)) := if (!(P.privatePart b))=true then {⟨b,r,J⟩} else ∅
  have hRank : (T.order.get n).rank=r := congrArg rank hN
  obtain ⟨i,E,hEC,hExact,hClass,hScore⟩ := printedDispatchNewFirstClassExact_from_owner_trial S P k r hr gap x T.W
    (T.active n.1) C T.center T.centerReads b w J K rfl hFresh
    (T.sourceParent_held n C b r J hJ hRank) hTarget (T.active_path_rungs n.1) hExt
  have hEq : T.active n.1 ∪ R=T.active (n.1+1) := by
    change _=placedThrough S P k T.R T.A T.order (n.1+1)
    rw [placedThrough_succ_eq S P k T.R T.A T.order n.1 n.2,hN,hFiber]
    rfl
  let D : T.Stage (n.1+1) := castRoster hEq E
  have hP : D.packet=E.packet := castRoster_packet hEq E
  have hDC : D.packet.Includes C.packet := by rwa [hP]
  refine ⟨i,D,hDC,?_,?_,⟨⟨hr.symm,b,i,J,hKey,?_,?_⟩⟩⟩
  · rwa [hP]
  · rw [hP,←hKey]
    exact hClass
  · rw [hP,←hKey]
    exact hClass
  · intro m hm hC
    have hk : k.1<(T.order.get n).rank.1 := (lt_add_one k.1).trans_eq
      (hr.trans (congrArg Subtype.val hRank).symm)
    have hOld := (T.mem_active_iff_of_lower n ⟨b,k,m⟩ hk).mp hm
    have hp := C.picked_eq_of_retained_packet D.packet hDC b k m (D.pick b k m) hOld (D.placed b k m hm)
    rw [hp]
    exact hScore m hOld hC

theorem stage_newExtraWithHeld (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (n : Fin T.order.length) (C : T.Stage n.1) (gap : PrintedWidthTwo (L:=L) a)
    (q r : Rank a) (hq : q.1=k.1+1) (hr : r.1=k.1+2) (h : q.1+1=r.1)
    (b : Bool) (hB : P.extra b=true) (key : PrintedExtraClassKey)
    (hN : T.order.get n=.extra r b key)
    (J : ℕ) (hJ : (⟨b,r,J⟩ : PrintedRawPairSource)∈T.R)
    (hKey : P.extraClassKey S k r hr b hB J=key)
    (hTarget : (P.extraClassKey S k r hr b hB J).2∉
      (C.packet.extraClasses b ((scheduleNode S r).physicalParentCode (T.sourceParent C b r J))).range)
    (hExt : PrintedRoleTrialBase (S:=S) (P:=P) (k:=k)
      (fun i : ℕ=>i∉(C.packet.extraClasses b ((scheduleNode S r).physicalParentCode (T.sourceParent C b r J))).domain)
      (fun i=>printedExtraClassFiniteLowerPort S P k q r hq h b (T.active n.1) (C.pick b)
        (printedRawExtraClassSlot S P k r hr b hB (T.sourceParent C b r J) i)) x) :
    ∃ (i : ℕ) (D : T.Stage (n.1+1)),D.packet.Includes C.packet ∧
      D.packet.facts=insert (PrintedLocalMatchCell.extraClass b (pairRawParentKey P S k r b i),
        (P.extraClassKey S k r hr b hB i).2,
        (P.extraClassKey S k r hr b hB J).2) C.packet.facts ∧
      D.packet.stableExtraClass P S k r hr b hB i key ∧ Nonempty (T.ExtraMemo D r b key) := by
  let w := T.sourceParent C b r J
  have hRank : (T.order.get n).rank=r := congrArg rank hN
  obtain ⟨i,E,hEC,hExact,hClass,hScore⟩ := printedDispatchNewExtraClassExact_from_owner_trial S P k q r hq hr h gap x T.W
    (T.active n.1) C T.center b hB w J (T.sourceParent_held n C b r J hJ hRank) hTarget hExt
  have hEq : T.active n.1=T.active (n.1+1) := by
    change _=placedThrough S P k T.R T.A T.order (n.1+1)
    rw [placedThrough_succ_eq S P k T.R T.A T.order n.1 n.2,hN]
    have hf : T.R.filter (fun d=>principal S P k d=.extra r b key)=∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr (fun d hd=>
        principal_ne_extra S P k r d b key (Finset.mem_filter.mp hd).2)
    rw [hf,Finset.union_empty]
    rfl
  let D : T.Stage (n.1+1) := castRoster hEq E
  have hP : D.packet=E.packet := castRoster_packet hEq E
  have hDC : D.packet.Includes C.packet := by rwa [hP]
  refine ⟨i,D,hDC,?_,?_,⟨⟨q,hq,hr,h,hB,i,J,hKey,?_,?_⟩⟩⟩
  · rwa [hP]
  · rw [hP,←hKey]
    exact hClass
  · rw [hP,←hKey]
    exact hClass
  · intro m hm hC
    have hOld : (⟨b,q,m⟩ : PrintedRawPairSource)∈T.active n.1 := hEq.symm ▸ hm
    have hp := C.picked_eq_of_retained_packet D.packet hDC b q m (D.pick b q m) hOld (D.placed b q m hm)
    rw [hp]
    exact hScore m hOld hC

end PrintedPairedChronologicalBlueprint
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPairedChronologicalBlueprint.stage_newFirstWithHeld
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPairedChronologicalBlueprint.stage_newExtraWithHeld

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 1650000

namespace PrintedPairedChronologicalBlueprint
open PrintedChartSlotDemand
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {P : PairWindowSpec} {k : Rank a} {x : Bool→Diagram (printedDiagramSpec S)}
    {B : TypedPairFinitePackets a} {U : Set (P.ExactPairChart S k)}

private def carry {D E : Finset (PrintedRawPairSource (a:=a))}
    {W : Bool→List (PrintedRawFiniteRead L S)}
    (h : D=E)
    (C : PrintedActualChartFiniteState P S k x (fun _=>printedIdReindexing (printedDiagramSpec S)) W D) :
    PrintedActualChartFiniteState P S k x (fun _=>printedIdReindexing (printedDiagramSpec S)) W E := h ▸ C

private theorem carry_packet {D E : Finset (PrintedRawPairSource (a:=a))}
    {W : Bool→List (PrintedRawFiniteRead L S)} (h : D=E)
    (C : PrintedActualChartFiniteState P S k x (fun _=>printedIdReindexing (printedDiagramSpec S)) W D) :
    (carry h C).packet=C.packet := by subst E; rfl

/-- A previously present first class keeps all its packet facts. Its
actual held representative supplies the memo, even if the canonical new
action would designate the opposite side's forced singleton. -/
theorem stage_oldFirst (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (n : Fin T.order.length) (C : T.Stage n.1)
    (r : Rank a) (hr : r.1=k.1+1) (key : PrintedFirstClassKey)
    (hN : T.order.get n=.first r key)
    (b : Bool) (J : ℕ) (hKey : P.firstClassKey S k r hr b J=key)
    (hFiber : T.R.filter (fun d=>principal S P k d=.first r key)=
      if (!(P.privatePart b))=true then {⟨b,r,J⟩} else ∅)
    (s : Bool) (j : ℕ) (hj : (⟨s,r,j⟩ : PrintedRawPairSource)∈T.active n.1)
    (hJ : P.firstClassKey S k r hr s j=key) :
    ∃ D : T.Stage (n.1+1),D.packet=C.packet ∧ Nonempty (T.FirstMemo D r key) := by
  have hEq : T.active n.1=T.active (n.1+1) := by
    change _=placedThrough S P k T.R T.A T.order (n.1+1)
    rw [placedThrough_succ_eq S P k T.R T.A T.order n.1 n.2,hN,hFiber]
    by_cases hf : (!(P.privatePart b))=true
    · rw [ite_eq_left hf]
      symm
      apply Finset.union_eq_left.mpr
      intro d hd
      obtain rfl := Finset.mem_singleton.mp hd
      exact (T.active_closed n.1).2.1 ⟨s,r,j⟩ hj ⟨b,r,J⟩
        ⟨hr,hr,hf,hJ.trans hKey.symm⟩
    · rw [ite_eq_right hf,Finset.union_empty]
      rfl
  let D : T.Stage (n.1+1) := carry hEq C
  have hd : (⟨s,r,j⟩ : PrintedRawPairSource)∈T.active (n.1+1) := hEq ▸ hj
  refine ⟨D,carry_packet hEq C,⟨⟨hr,s,D.pick s r j,j,hJ,?_,?_⟩⟩⟩
  · intro E hED
    have he := D.placed s r j hd E hED
    change (E.installedReindex P S k s).perm r (D.pick s r j)=j at he
    rw [he]
    exact hJ
  · intro m hm _
    exact T.matched_incident (n.1+1) D s k r hr.symm j m hd hm

/-- A previously present extra class is virtual in this action. Its
bare class memo is read via an actually held same-side representative. -/
theorem stage_oldExtra (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (n : Fin T.order.length) (C : T.Stage n.1)
    (q r : Rank a) (hq : q.1=k.1+1) (hr : r.1=k.1+2) (h : q.1+1=r.1)
    (b : Bool) (hb : P.extra b=true) (key : PrintedExtraClassKey)
    (hN : T.order.get n=.extra r b key)
    (j : ℕ) (hj : (⟨b,r,j⟩ : PrintedRawPairSource)∈T.active n.1)
    (hJ : P.extraClassKey S k r hr b hb j=key) :
    ∃ D : T.Stage (n.1+1),D.packet=C.packet ∧ Nonempty (T.ExtraMemo D r b key) := by
  have hEq : T.active n.1=T.active (n.1+1) := by
    change _=placedThrough S P k T.R T.A T.order (n.1+1)
    rw [placedThrough_succ_eq S P k T.R T.A T.order n.1 n.2,hN]
    have hf : T.R.filter (fun d=>principal S P k d=.extra r b key)=∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr (fun d hd=>
        principal_ne_extra S P k r d b key (Finset.mem_filter.mp hd).2)
    rw [hf,Finset.union_empty]
    rfl
  let D : T.Stage (n.1+1) := carry hEq C
  have hd : (⟨b,r,j⟩ : PrintedRawPairSource)∈T.active (n.1+1) := hEq ▸ hj
  refine ⟨D,carry_packet hEq C,⟨⟨q,hq,hr,h,hb,D.pick b r j,j,hJ,?_,?_⟩⟩⟩
  · intro E hED
    have he := D.placed b r j hd E hED
    change (E.installedReindex P S k b).perm r (D.pick b r j)=j at he
    rw [he]
    exact hJ
  · intro m hm _
    exact T.matched_incident (n.1+1) D b q r h j m hd hm

end PrintedPairedChronologicalBlueprint
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPairedChronologicalBlueprint.stage_oldFirst
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPairedChronologicalBlueprint.stage_oldExtra

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

namespace PrintedPairedChronologicalBlueprint
open PrintedChartSlotDemand
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {P : PairWindowSpec} {k : Rank a} {x : Bool→Diagram (printedDiagramSpec S)}
    {B : TypedPairFinitePackets a} {U : Set (P.ExactPairChart S k)}

/-- A new first-class fact can place only the physically compelled singleton. -/
theorem reachableNewFirst (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (gap : PrintedWidthTwo (L:=L) a) (n : Fin T.order.length)
    (C : T.Stage n.1) (D : T.Stage (n.1+1)) (hC : C.Clean) (reg : T.Registry C)
    (origins : T.ClassProvenance C) (hDC : D.packet.Includes C.packet)
    (r : Rank a) (hr : r.1=k.1+1) (key : PrintedFirstClassKey)
    (hN : T.order.get n=.first r key) (b : Bool) (i J : ℕ)
    (hJ : (⟨b,r,J⟩ : PrintedRawPairSource)∈T.R)
    (hKey : P.firstClassKey S k r hr b J=key)
    (hHold : D.packet.stableFirstClass P S k r hr b i key)
    (hFact : D.packet.facts=insert (PrintedLocalMatchCell.firstClass
      (pairRawParentKey P S k r b i) (P.firstClassKey S k r hr b i).2.1,
      (P.firstClassKey S k r hr b i).2.2,(P.firstClassKey S k r hr b J).2.2) C.packet.facts) :
    D.Clean ∧ T.ClassProvenance D := by
  have hI := hHold D.packet (fun _=>Finset.Subset.refl _)
  constructor
  · apply T.clean_of_insertFact n C D hC hDC _ hFact
    intro d hd
    obtain ⟨hRaw,hS⟩ := List.mem_filter.mp hd
    obtain ⟨_,hdR,hS',hK⟩ :=
      PrintedRawPairSource.firstClassRawAnchor_forcedSingleton S P k r hr b i hRaw hS
    have hdRank : d.rank=r := Subtype.ext (hdR.trans hr.symm)
    rcases d with ⟨s,q,j⟩
    change q=r at hdRank
    subst q
    have hTgt :=
      (D.packet.firstKey_iff P S gap k r hr b s i j).2 hK
    rw [hI] at hTgt
    let A : PrintedRawPairSource (a:=a) := ⟨s,r,(D.packet.installedReindex P S k s).perm r j⟩
    have hR : A∈T.R := T.singletonClosed ⟨b,r,J⟩ hJ A ⟨hr,hr,hS',hKey.trans hTgt⟩
    have hp : principal S P k A=.first r key := by
      have hs : A.rank.1=k.1+1 ∧ (!(P.privatePart A.side))=true := ⟨hr,hS'⟩
      simp only [principal,dite_eq_left hs,firstDemand]
      exact congrArg (PrintedChartSlotDemand.first r) hTgt.symm
    change A∈placedThrough S P k T.R T.A T.order (n.1+1)
    rw [placedThrough_succ_eq S P k T.R T.A T.order n.1 n.2,hN]
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hR,hp⟩)
  · apply T.classProvenance_of_insertFact gap n C D reg origins hDC _ hFact
    · intro q hq s u t e
      have hq' : q=r := Subtype.ext (hq.trans hr.symm)
      subst q
      obtain ⟨e1,e2⟩ := Prod.mk.inj e
      obtain ⟨ep,eK⟩ := PrintedLocalMatchCell.firstClass.inj e1
      have eNum := congrArg Prod.fst e2
      have eKey : P.firstClassKey S k r hq s u=P.firstClassKey S k r hr b i :=
        Prod.ext ep (Prod.ext eK eNum)
      have hTgt := (D.packet.firstKey_iff P S gap k r hr s b u i).2 eKey
      rw [hI] at hTgt
      exact Or.inr ((firedBefore_succ n.2 _).2 (Or.inr (hN.trans (congrArg (PrintedChartSlotDemand.first r) hTgt.symm))))
    · intro q hq s hs u t e
      cases (congrArg Prod.fst e)

theorem reachableNewExtra (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (gap : PrintedWidthTwo (L:=L) a) (n : Fin T.order.length)
    (C : T.Stage n.1) (D : T.Stage (n.1+1)) (hC : C.Clean) (reg : T.Registry C)
    (origins : T.ClassProvenance C) (hDC : D.packet.Includes C.packet)
    (r : Rank a) (hr : r.1=k.1+2) (b : Bool) (hb : P.extra b=true) (key : PrintedExtraClassKey)
    (hN : T.order.get n=.extra r b key) (i J : ℕ)
    (hHold : D.packet.stableExtraClass P S k r hr b hb i key)
    (hFact : D.packet.facts=insert (PrintedLocalMatchCell.extraClass b (pairRawParentKey P S k r b i),
      (P.extraClassKey S k r hr b hb i).2,(P.extraClassKey S k r hr b hb J).2) C.packet.facts) :
    D.Clean ∧ T.ClassProvenance D := by
  have hI := hHold D.packet (fun _=>Finset.Subset.refl _)
  constructor
  · apply T.clean_of_insertFact n C D hC hDC _ hFact
    intro d hd
    exact False.elim (List.not_mem_nil hd)
  · apply T.classProvenance_of_insertFact gap n C D reg origins hDC _ hFact
    · intro q hq s u t e
      cases (congrArg Prod.fst e)
    · intro q hq s hs u t e
      have hq' : q=r := Subtype.ext (hq.trans hr.symm)
      subst q
      obtain ⟨e1,e2⟩ := Prod.mk.inj e
      obtain ⟨es,ep⟩ := PrintedLocalMatchCell.extraClass.inj e1
      subst s
      have eNum := congrArg Prod.fst e2
      have eKey : P.extraClassKey S k r hq b hs u=P.extraClassKey S k r hr b hb i := Prod.ext ep eNum
      have hTgt := (D.packet.extraKey_iff P S gap k r hr b hb u i).2 eKey
      rw [hI] at hTgt
      exact Or.inr ((firedBefore_succ n.2 _).2 (Or.inr (hN.trans (congrArg (PrintedChartSlotDemand.extra r b) hTgt.symm))))

end PrintedPairedChronologicalBlueprint
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPairedChronologicalBlueprint.reachableNewFirst
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPairedChronologicalBlueprint.reachableNewExtra

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000

namespace PrintedPairedChronologicalBlueprint
open PrintedChartSlotDemand
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {P : PairWindowSpec} {k : Rank a} {x : Bool→Diagram (printedDiagramSpec S)}
    {B : TypedPairFinitePackets a} {U : Set (P.ExactPairChart S k)}

/-- Only the physical finite role requests, with canonical chosen-side
first-class and same-side extra-class donors. No packet extension assumed. -/
structure LiteralFreshClassTrials (T : PrintedPairedChronologicalBlueprint S P k x B U) : Prop where
  first : ∀ (n : Fin T.order.length) (C : T.Stage n.1)
    (r : Rank a) (hr : r.1=k.1+1) (key : PrintedFirstClassKey),
    T.order.get n=.first r key →
    ∀ (b : Bool) (J : ℕ), (⟨b,r,J⟩ : PrintedRawPairSource)∈T.R →
    P.firstClassKey S k r hr b J=key →
    T.R.filter (fun d=>principal S P k d=.first r key)=
      (if (!(P.privatePart b))=true then {⟨b,r,J⟩} else ∅) →
    let K := (P.classDigitRaw S k r hr b J).1
    PrintedRoleTrialBase (S:=S) (P:=P) (k:=k)
      (fun i : ℕ=>i∉(C.packet.firstClasses ((scheduleNode S r).physicalParentCode (T.sourceParent C b r J)) K.1).domain)
      (fun i=>printedFirstClassPort S P k r hr.symm b (T.active n.1) (C.pick b)
        (printedRawFirstClassSlot S P k r hr b (T.sourceParent C b r J) K i)) x
  extra : ∀ (n : Fin T.order.length) (C : T.Stage n.1)
    (q r : Rank a) (hq : q.1=k.1+1) (hr : r.1=k.1+2) (h : q.1+1=r.1)
    (b : Bool) (hb : P.extra b=true) (key : PrintedExtraClassKey),
    T.order.get n=.extra r b key →
    ∀ (J : ℕ), (⟨b,r,J⟩ : PrintedRawPairSource)∈T.R →
    P.extraClassKey S k r hr b hb J=key →
    PrintedRoleTrialBase (S:=S) (P:=P) (k:=k)
      (fun i : ℕ=>i∉(C.packet.extraClasses b ((scheduleNode S r).physicalParentCode (T.sourceParent C b r J))).domain)
      (fun i=>printedExtraClassFiniteLowerPort S P k q r hq h b (T.active n.1) (C.pick b)
        (printedRawExtraClassSlot S P k r hr b hb (T.sourceParent C b r J) i)) x

theorem samePacket_reachable (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (gap : PrintedWidthTwo (L:=L) a) (n : Fin T.order.length) (C : T.Stage n.1)
    (D : T.Stage (n.1+1)) (hC : C.Clean) (reg : T.Registry C) (origins : T.ClassProvenance C)
    (hEq : D.packet=C.packet) : D.packet.Includes C.packet ∧ D.Clean ∧ T.ClassProvenance D := by
  have hDC : D.packet.Includes C.packet := by
    rw [hEq]
    exact fun _=>Finset.Subset.refl _
  refine ⟨hDC,?_,⟨?_,?_⟩⟩
  · intro d hd
    have hdC : d∈C.packet.realRawAnchors S P k C.finite := by
      simpa only [hEq] using hd
    rw [hEq]
    exact placedThrough_step_mono S P k T.R T.A T.order n.1 n.2 (hC d hdC)
  · intro r hr b u t ht
    exact T.knownFirst_advance gap n C D hDC reg r hr b u
      (origins.first r hr b u t (by simpa only [hEq] using ht))
  · intro r hr b hb u t ht
    exact T.knownExtra_advance gap n C D hDC reg r hr b hb u
      (origins.extra r hr b hb u t (by simpa only [hEq] using ht))

theorem reachableFirstAction (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (gap : PrintedWidthTwo (L:=L) a) (trials : T.LiteralFreshClassTrials)
    (n : Fin T.order.length) (C : T.Stage n.1) (clean : C.Clean)
    (reg : T.Registry C) (origins : T.ClassProvenance C)
    (r : Rank a) (key : PrintedFirstClassKey) (hN : T.order.get n=.first r key) :
    ∃ D : T.Stage (n.1+1),D.packet.Includes C.packet ∧ D.Clean ∧ T.ClassProvenance D ∧
      Nonempty (T.FirstMemo D r key) := by
  obtain ⟨hr,b,J,hJ,hK,hFiber⟩ := T.currentFirstCarrier n r key hN
  by_cases hRange : (P.firstClassKey S k r hr b J).2.2∈(C.packet.firstClasses
    ((scheduleNode S r).physicalParentCode (T.sourceParent C b r J)) (P.firstClassKey S k r hr b J).2.1).range
  · obtain ⟨s,j,hj,hKey⟩ := T.firstRange_real_at_its_action n C origins r hr key hN b J hK
      (by simpa only [hK] using hRange)
    obtain ⟨D,hEq,hMemo⟩ := T.stage_oldFirst n C r hr key hN b J hK hFiber s j hj hKey
    obtain ⟨hDC,hD,hOrig⟩ := T.samePacket_reachable gap n C D clean reg origins hEq
    exact ⟨D,hDC,hD,hOrig,hMemo⟩
  · have hFresh := T.first_freshSingleton_target n C r hr b J hRange
    obtain ⟨i,D,hDC,hEq,hHeld,hMemo⟩ := T.stage_newFirstWithHeld n C gap r hr.symm key hN
      b J hJ hK hFiber (fun _=>hFresh) hRange (trials.first n C r hr key hN b J hJ hK hFiber)
    obtain ⟨hD,hOrig⟩ := T.reachableNewFirst gap n C D clean reg origins hDC r hr key hN b i J hJ hK hHeld hEq
    exact ⟨D,hDC,hD,hOrig,hMemo⟩

theorem reachableExtraAction (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (gap : PrintedWidthTwo (L:=L) a) (trials : T.LiteralFreshClassTrials)
    (n : Fin T.order.length) (C : T.Stage n.1) (clean : C.Clean)
    (reg : T.Registry C) (origins : T.ClassProvenance C)
    (r : Rank a) (b : Bool) (key : PrintedExtraClassKey) (hN : T.order.get n=.extra r b key) :
    ∃ D : T.Stage (n.1+1),D.packet.Includes C.packet ∧ D.Clean ∧ T.ClassProvenance D ∧
      Nonempty (T.ExtraMemo D r b key) := by
  obtain ⟨hr,hb,J,hJ,hK⟩ := T.currentExtraCarrier n r b key hN
  have hq : k.1+1<a := ((lt_add_one (k.1+1)).trans_eq
    (show (k.1+1)+1=r.1 by rw [hr,add_assoc,one_add_one_eq_two])).trans r.2
  let q : Rank a := ⟨k.1+1,hq⟩
  have hqr : q.1+1=r.1 := by change k.1+1+1=r.1; rw [hr,add_assoc,one_add_one_eq_two]
  by_cases hRange : (P.extraClassKey S k r hr b hb J).2∈(C.packet.extraClasses b
    ((scheduleNode S r).physicalParentCode (T.sourceParent C b r J))).range
  · obtain ⟨j,hj,hKey⟩ := T.extraRange_real_at_its_action n C origins r hr b hb key hN J hK
      (by simpa only [hK] using hRange)
    obtain ⟨D,hEq,hMemo⟩ := T.stage_oldExtra n C q r rfl hr hqr b hb key hN j hj hKey
    obtain ⟨hDC,hD,hOrig⟩ := T.samePacket_reachable gap n C D clean reg origins hEq
    exact ⟨D,hDC,hD,hOrig,hMemo⟩
  · obtain ⟨i,D,hDC,hEq,hHeld,hMemo⟩ := T.stage_newExtraWithHeld n C gap q r rfl hr hqr b hb key
      hN J hJ hK hRange (trials.extra n C q r rfl hr hqr b hb key hN J hJ hK)
    obtain ⟨hD,hOrig⟩ := T.reachableNewExtra gap n C D clean reg origins hDC r hr b hb key hN i J hHeld hEq
    exact ⟨D,hDC,hD,hOrig,hMemo⟩

end PrintedPairedChronologicalBlueprint
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPairedChronologicalBlueprint.reachableFirstAction
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPairedChronologicalBlueprint.reachableExtraAction

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

namespace PrintedPairedChronologicalBlueprint
open PrintedChartSlotDemand
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {P : PairWindowSpec} {k : Rank a} {x : Bool→Diagram (printedDiagramSpec S)}
    {B : TypedPairFinitePackets a} {U : Set (P.ExactPairChart S k)}

/-- The printed ordinary, fresh-class and existing-member local trials.
They are tests on the source values; they do not assert a packet extension. -/
structure LiteralTrials (T : PrintedPairedChronologicalBlueprint S P k x B U) : Prop where
  ordinary : T.LiteralOrdinaryTrials
  freshClass : T.LiteralFreshClassTrials
  existingMember : T.LiteralExistingClassTrials

theorem reachableStep (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (gap : PrintedWidthTwo (L:=L) a) (hz : P.PhysicalPairCompatible S k x) (A : T.LiteralTrials)
    (n : Fin T.order.length) (C : T.Stage n.1)
    (clean : C.Clean) (reg : T.Registry C) (origins : T.ClassProvenance C) :
    ∃ D : T.Stage (n.1+1),D.packet.Includes C.packet ∧ D.Clean ∧ T.Registry D ∧ T.ClassProvenance D := by
  cases h : T.order.get n with
  | vertex r key =>
    obtain ⟨E,hE⟩ := T.dispatchVertex_of_literalTrials gap A.ordinary
      (T.existingClassVertexActions_of_literalTrials gap hz A.existingMember) n C reg clean r key h
    obtain ⟨D,hD,hClean,hOrig⟩ := T.trimVertex_reachable gap n C clean reg origins E hE
    refine ⟨D,hD,hClean,reg.advance T n C D hD ?_ ?_,hOrig⟩
    · intro _ _ he
      rw [h] at he
      cases he
    · intro _ _ _ he
      rw [h] at he
      cases he
  | first r key =>
    obtain ⟨D,hD,hClean,hOrig,hMemo⟩ := T.reachableFirstAction gap A.freshClass n C clean reg origins r key h
    refine ⟨D,hD,hClean,reg.advance T n C D hD ?_ ?_,hOrig⟩
    · intro r' key' he
      rw [h] at he
      cases he
      exact hMemo
    · intro _ _ _ he
      rw [h] at he
      cases he
  | extra r b key =>
    obtain ⟨D,hD,hClean,hOrig,hMemo⟩ := T.reachableExtraAction gap A.freshClass n C clean reg origins r b key h
    refine ⟨D,hD,hClean,reg.advance T n C D hD ?_ ?_,hOrig⟩
    · intro _ _ he
      rw [h] at he
      cases he
    · intro r' b' key' he
      rw [h] at he
      cases he
      exact hMemo

private def castExecutionStage {D E : Finset (PrintedRawPairSource (a:=a))}
    {W : Bool→List (PrintedRawFiniteRead L S)} (h : D=E)
    (C : PrintedActualChartFiniteState P S k x (fun _=>printedIdReindexing (printedDiagramSpec S)) W D) :
    PrintedActualChartFiniteState P S k x (fun _=>printedIdReindexing (printedDiagramSpec S)) W E := h ▸ C

private theorem castExecutionStage_packet {D E : Finset (PrintedRawPairSource (a:=a))}
    {W : Bool→List (PrintedRawFiniteRead L S)} (h : D=E)
    (C : PrintedActualChartFiniteState P S k x (fun _=>printedIdReindexing (printedDiagramSpec S)) W D) :
    (castExecutionStage h C).packet=C.packet := by subst E; rfl

private theorem castExecutionStage_clean {D E : Finset (PrintedRawPairSource (a:=a))}
    {W : Bool→List (PrintedRawFiniteRead L S)} (h : D=E)
    (C : PrintedActualChartFiniteState P S k x (fun _=>printedIdReindexing (printedDiagramSpec S)) W D) :
    (castExecutionStage h C).Clean ↔ C.Clean := by subst E; rfl

theorem executeLiteralTrials (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (gap : PrintedWidthTwo (L:=L) a) (hz : P.PhysicalPairCompatible S k x) (A : T.LiteralTrials)
    (hClean : T.initial.Clean) (hRep : PrintedRepresentedClassFacts S P k T.initial.packet T.A) :
    ∃ C : PrintedFiniteTypedPacket (a:=a), C.1.Includes B ∧ P.testsFromFiniteStage S k x U C.1 := by
  have run (n : ℕ) (hn : n≤T.order.length) :
      ∃ C : T.Stage n,C.packet.Includes B ∧ C.Clean ∧ T.Registry C ∧ T.ClassProvenance C := by
    induction n with
    | zero =>
      let C : T.Stage 0 := castExecutionStage T.active_zero.symm T.initial
      have hEq : C.packet=T.initial.packet := castExecutionStage_packet _ _
      refine ⟨C,hEq.symm ▸ T.initialIncludes,(castExecutionStage_clean _ _).2 hClean,Registry.zero T C,?_⟩
      exact ClassProvenance.zero T C (hEq.symm ▸ hRep)
    | succ n ih =>
      have hn' : n<T.order.length := hn
      obtain ⟨C,hC,hCL,hReg,hProv⟩ := ih hn'.le
      obtain ⟨D,hD,hDL,hRegD,hProvD⟩ := T.reachableStep gap hz A ⟨n,hn'⟩ C hCL hReg hProv
      exact ⟨D,TypedPairFinitePackets.includes_trans hC hD,hDL,hRegD,hProvD⟩
  obtain ⟨C,hC,_,_,_⟩ := run T.order.length le_rfl
  let E := castExecutionStage T.active_end C
  have hE : E.packet.Includes B := by
    rw [show E.packet=C.packet from castExecutionStage_packet _ _]
    exact hC
  refine ⟨⟨E.packet,E.finite⟩,hE,?_⟩
  have hc : P.PhysicalPairCompatible S k
      (fun b=>(printedIdReindexing (printedDiagramSpec S)).map (x b)) := by
    simpa only [printedIdReindexing_map] using hz
  have h := E.certifies gap hc U T.coverReads T.sufficient
  simpa only [printedIdReindexing_map] using h

end PrintedPairedChronologicalBlueprint

/-- Exact one-requirement density certificate for physically paired charts. -/
theorem printedPaired_finiteDensity_of_literalTrials
    {L : LadderSystem.{u}} {a : Ordinal.{u}} (S : PrintedSchedule L a)
    (P : PairWindowSpec) (k : Rank a)
    (x : Bool→Diagram (printedDiagramSpec S)) (hz : P.PhysicalPairCompatible S k x)
    (hDistinct : P.PointOwnersDistinct S k x) (hc : Countable (Rank a))
    (gap : PrintedWidthTwo (L:=L) a)
    (B : TypedPairFinitePackets a) (hB : B.facts.Finite) (U : Set (P.ExactPairChart S k)) (hU : IsOpen U)
    (hSections : ∀ A : Finset (PrintedRawPairSource (a:=a)),
      Dense ((fun q=>(P.selectedPayloadSplit S k A).symm
        (((P.selectedPayloadSplit S k A) (PrintedActualOldPathSeed.temporaryChart (B:=B) (z:=x))).1,q)) ⁻¹' U))
    (hTrials : ∀ T : PrintedPairedChronologicalBlueprint S P k x B U,T.LiteralTrials) :
    ∃ C : PrintedFiniteTypedPacket (a:=a), C.1.Includes B ∧ P.testsFromFiniteStage S k x U C.1 := by
  obtain ⟨T,hCL,hRep⟩ := printedPairedChronologicalBlueprint_exists_clean S P k x hz hDistinct hc gap B hB U hU hSections
  exact T.executeLiteralTrials gap hz (hTrials T) hCL hRep

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPairedChronologicalBlueprint.reachableStep
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPairedChronologicalBlueprint.executeLiteralTrials
#print axioms InvariantsUniversality.Chapter4.Interval.printedPaired_finiteDensity_of_literalTrials
