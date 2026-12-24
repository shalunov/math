import IUPrintedPairedExistingClassExecutionStock

universe u

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

namespace PrintedActualChartFiniteState
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a} {P : PairWindowSpec}
    {k : Rank a} {x : Bool→Diagram (printedDiagramSpec S)}
    {W : Bool→List (PrintedRawFiniteRead L S)} {A : Finset (PrintedRawPairSource (a:=a))}

def pickedSource (C : PrintedActualChartFiniteState P S k x
    (fun _=>printedIdReindexing (printedDiagramSpec S)) W A)
    (d : PrintedRawPairSource (a:=a)) : PrintedRawPairSource (a:=a) :=
  ⟨d.side,d.rank,C.pick d.side d.rank d.index⟩

theorem installed_pickedSource
    (C : PrintedActualChartFiniteState P S k x
      (fun _=>printedIdReindexing (printedDiagramSpec S)) W A)
    (d : PrintedRawPairSource (a:=a)) (h : d∈A) :
    PrintedRawPairSource.motionImage (C.packet.installedReindex P S k) (C.pickedSource d)=d := by
  rcases d with ⟨b,r,j⟩
  have hp := C.placed b r j h C.packet (fun _=>Finset.Subset.refl _)
  change (C.packet.installedReindex P S k b).perm r (C.pick b r j)=j at hp
  exact congrArg (fun n => (⟨b,r,n⟩ : PrintedRawPairSource (a:=a))) hp

theorem pickedSource_preserves_parent
    (C : PrintedActualChartFiniteState P S k x
      (fun _=>printedIdReindexing (printedDiagramSpec S)) W A)
    (b : Bool) (r : Rank a) (j : ℕ) (p : ParentSpec r) (hp : (scheduleNode S r).parent=some p)
    (hj : (⟨b,r,j⟩ : PrintedRawPairSource (a:=a))∈A)
    (hPar : (⟨b,p.rank.1,p.parent j⟩ : PrintedRawPairSource (a:=a))∈A) :
    p.parent (C.pick b r j)=C.pick b p.rank.1 (p.parent j) := by
  let G := C.packet.installedReindex P S k b
  have hChild := C.placed b r j hj C.packet (fun _=>Finset.Subset.refl _)
  have hParent := C.placed b p.rank.1 (p.parent j) hPar C.packet (fun _=>Finset.Subset.refl _)
  change G.perm r (C.pick b r j)=j at hChild
  change G.perm p.rank.1 (C.pick b p.rank.1 (p.parent j))=p.parent j at hParent
  apply (G.perm p.rank.1).injective
  rw [←G.parent r p (((printedDiagramAddressData S).nodeParent r).trans hp),hChild,hParent]

/-- Exact whole-roster pruning. Start at the old packet, or
that packet plus the explicitly chosen virtual facts. A donor
state can be trimmed to the literal physical reads of its active
roster. It retains its old score tests and all chosen indices,
without inheriting any other occupancy from the donor. -/
theorem trimToPhysicalRoster
    (C : PrintedActualChartFiniteState P S k x
      (fun _=>printedIdReindexing (printedDiagramSpec S)) W A)
    (B : TypedPairFinitePackets a) (hB : C.packet.Includes B) (hFin : B.facts.Finite)
    (hAnc : ∀ d∈A,∀ p : ParentSpec d.rank,(scheduleNode S d.rank).parent=some p →
      (⟨d.side,p.rank.1,p.parent d.index⟩ : PrintedRawPairSource (a:=a))∈A) :
    ∃ E : PrintedActualChartFiniteState P S k x
        (fun _=>printedIdReindexing (printedDiagramSpec S)) W A,
      E.packet.Includes B ∧ E.pick=C.pick ∧
      E.packet.facts=B.facts ∪ C.packet.motionReadFacts
        (printedRawRosterReads S P k (A.toList.map C.pickedSource)) := by
  let M := C.packet
  let Q := A.toList.map C.pickedSource
  have hQ : ∀ d∈Q,∀ p : ParentSpec d.rank,(scheduleNode S d.rank).parent=some p →
      (⟨d.side,p.rank.1,p.parent d.index⟩ : PrintedRawPairSource (a:=a))∈Q := by
    intro d hd p hp
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
    rcases e with ⟨b,r,j⟩
    have he' := Finset.mem_toList.mp he
    have hPar := hAnc ⟨b,r,j⟩ he' p hp
    have hParent := C.pickedSource_preserves_parent b r j p hp he' hPar
    apply List.mem_map.mpr
    refine ⟨⟨b,p.rank.1,p.parent j⟩,Finset.mem_toList.mpr hPar,?_⟩
    exact congrArg (fun n => (⟨b,p.rank.1,n⟩ : PrintedRawPairSource (a:=a))) hParent.symm
  have hBelow : B.BelowMotion M :=
    fun c i j h => (C.packet.cell c).perm_matches (hB c h)
  obtain ⟨D,hDB,_,hD,hFacts,hStable⟩ :=
    B.freezeRawRoster_exact S P k M hBelow hFin Q hQ
  let E : PrintedActualChartFiniteState P S k x
      (fun _=>printedIdReindexing (printedDiagramSpec S)) W A :=
    { packet := D
      finite := hD
      pick := C.pick
      placed := by
        intro b r j hj
        let s := C.pickedSource ⟨b,r,j⟩
        have hS : s∈Q := List.mem_map.mpr ⟨⟨b,r,j⟩,Finset.mem_toList.mpr hj,rfl⟩
        have hs := hStable s hS
        have hDest := congrArg PrintedRawPairSource.index (C.installed_pickedSource ⟨b,r,j⟩ hj)
        change (M.installedReindex P S k b).perm r (C.pick b r j)=j at hDest
        change D.stableVertex P S k r b (C.pick b r j)
          ((M.installedReindex P S k b).perm r (C.pick b r j)) at hs
        change D.stableVertex P S k r b (C.pick b r j) j
        simpa only [hDest] using hs
      scores := C.scores }
  exact ⟨E,hDB,rfl,hFacts⟩

end PrintedActualChartFiniteState
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedActualChartFiniteState.trimToPhysicalRoster


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

/-- Physical occupancy in a trimmed packet has exactly two
sources: fact cells explicitly held before the transition,
and the local read footprint of the requested physical roster.
This assertion has no semantic class-member surrogates. -/
theorem TypedPairFinitePackets.realRawAnchors_from_trim {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (B M D : TypedPairFinitePackets a) (hB : B.facts.Finite) (hD : D.facts.Finite)
    (Q : List (PrintedRawPairSource (a:=a)))
    (hFacts : D.facts=B.facts ∪ M.motionReadFacts (printedRawRosterReads S P k Q))
    (d : PrintedRawPairSource (a:=a)) :
    d∈D.realRawAnchors S P k hD ↔
      d∈B.realRawAnchors S P k hB ∨
      ∃ e∈Q,∃ c i,(c,i)∈printedLocalChildReads P k e.rank e.side
        (pairRawParentKey P S k e.rank e.side e.index)
        (actualPairRankPosition S P k e.rank e.side e.index).2 ∧
        d∈c.realAnchors S P k i := by
  constructor
  · intro hd
    obtain ⟨c,i,j,hg,ha⟩ := (D.realRawAnchors_iff S P k hD d).1 hd
    rw [hFacts] at hg
    rcases hg with hb|⟨hs,_⟩
    · exact Or.inl ((B.realRawAnchors_iff S P k hB d).2 ⟨c,i,j,hb,ha⟩)
    · obtain ⟨e,he,hs⟩ := List.mem_flatMap.mp hs
      exact Or.inr ⟨e,he,c,i,hs,ha⟩
  · rintro (hb|⟨e,he,c,i,hs,ha⟩)
    · obtain ⟨c,i,j,hg,ha⟩ := (B.realRawAnchors_iff S P k hB d).1 hb
      exact (D.realRawAnchors_iff S P k hD d).2 ⟨c,i,j,by rw [hFacts]; exact Or.inl hg,ha⟩
    · refine (D.realRawAnchors_iff S P k hD d).2 ⟨c,i,(M.cell c).perm i,?_,ha⟩
      rw [hFacts]
      exact Or.inr ⟨List.mem_flatMap.mpr ⟨e,he,hs⟩,rfl⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.TypedPairFinitePackets.realRawAnchors_from_trim


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem PrintedRawPairSource.atPhysicalChild_fields {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k r : Rank a) (s : Bool)
    (p : ℕ) (c : (P.childAt k r s).Digit) {d : PrintedRawPairSource (a:=a)}
    (hd : d∈PrintedRawPairSource.atPhysicalChild S P k r s p c) :
    ∃ i : ℕ,(⟨s,r,i⟩ : PrintedRawPairSource (a:=a))=d ∧
      pairRawParentKey P S k r s i=p ∧ (actualPairRankPosition S P k r s i).2=c := by
  let f := PrintedRawPairSource.atPhysicalChild_mk_iff S P k r s p
  unfold PrintedRawPairSource.atPhysicalChild at hd
  split at hd
  · obtain rfl := List.mem_singleton.mp hd
    exact ⟨_,rfl,(f _ c).mp (by unfold PrintedRawPairSource.atPhysicalChild; split <;> simp_all)⟩
  · exact False.elim (List.not_mem_nil hd)

theorem PrintedRawPairSource.atPhysicalChild_own {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k r : Rank a) (s : Bool) (i : ℕ)
    {d : PrintedRawPairSource (a:=a)}
    (hd : d∈PrintedRawPairSource.atPhysicalChild S P k r s
      (pairRawParentKey P S k r s i) (actualPairRankPosition S P k r s i).2) :
    d=⟨s,r,i⟩ := by
  obtain ⟨j,rfl,hP,hC⟩ := PrintedRawPairSource.atPhysicalChild_fields S P k r s _ _ hd
  congr
  apply (actualPairRankPosition S P k r s).injective
  exact Prod.ext ((scheduleNode S r).physicalParentCode.injective hP) hC

private theorem castPlain_numbering (c : PairChildSpec) (h : c=.plain) (n : ℕ) :
    Equiv.cast (congrArg PairChildSpec.Digit h) (c.numbering n)=PairChildSpec.plain.numbering n := by
  subst c
  rfl

theorem PrintedRawPairSource.prefixRawAnchor_sameOwner {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k r : Rank a) (hr : r.1<k.1)
    (s : Bool) (i : ℕ) {d : PrintedRawPairSource (a:=a)}
    (hd : d∈(PrintedLocalMatchCell.prefixCell r (pairRawParentKey P S k r s i)).rawAnchors
      S P k (Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_belowSplit k r s hr))
        (actualPairRankPosition S P k r s i).2)) :
    (⟨s,r,i⟩ : PrintedRawPairSource (a:=a)).SameOwner S P k d := by
  simp only [PrintedLocalMatchCell.rawAnchors,dite_eq_left hr] at hd
  obtain ⟨t,_,hd⟩ := List.mem_flatMap.mp hd
  obtain ⟨j,rfl,hP,hC⟩ := PrintedRawPairSource.atPhysicalChild_fields S P k r t _ _ hd
  let T := scheduleNode S r
  have hD (b : Bool) (n : ℕ) :
      Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_belowSplit k r b hr))
        (actualPairRankPosition S P k r b n).2=PairChildSpec.plain.numbering (T.slot n) := by
    unfold actualPairRankPosition
    rw [NodeChart.pairPosition_slot]
    exact castPlain_numbering _ (P.childAt_belowSplit k r b hr) _
  have hSlot : T.slot j=T.slot i := by
    apply PairChildSpec.plain.numbering.injective
    rw [←hD t j,←hD s i,hC,Equiv.apply_symm_apply]
  have hParent : printedNodePhysicalParent T j=printedNodePhysicalParent T i := by
    simpa only [pairRawParentKey,actualPairRankPosition,NodeChart.pairPosition_parentSlot,
      printedNodePhysicalParent] using hP
  have hj : j=i := printedNode_inj_parent_and_slot T j i hParent hSlot
  subst j
  exact ⟨rfl,by simp [PairWindowSpec.vertexOwner,hr]⟩

#print axioms PrintedRawPairSource.atPhysicalChild_own
#print axioms PrintedRawPairSource.prefixRawAnchor_sameOwner

end
end InvariantsUniversality.Chapter4.Interval

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem PrintedRawPairSource.sharedSplitRawAnchor_sameOwner {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a) (s : Bool) (i u : ℕ)
    (hU : (P.splitDigitRaw S k s i).1=.inl u)
    {d : PrintedRawPairSource (a:=a)}
    (hd : d∈(PrintedLocalMatchCell.shared (pairRawParentKey P S k k s i)).rawAnchors S P k u) :
    (⟨s,k,i⟩ : PrintedRawPairSource (a:=a)).SameOwner S P k d := by
  simp only [PrintedLocalMatchCell.rawAnchors] at hd
  obtain ⟨t,_,hd⟩ := List.mem_flatMap.mp hd
  obtain ⟨j,rfl,hP,hC⟩ := PrintedRawPairSource.atPhysicalChild_fields S P k k t _ _ hd
  have hD : P.splitDigitRaw S k t j=⟨.inl u,trivial⟩ := by
    change printedChildAtSplit P k t (actualPairRankPosition S P k k t j).2=_
    rw [hC,Equiv.apply_symm_apply]
  refine ⟨rfl,?_⟩
  change P.vertexOwner S k k s i=P.vertexOwner S k k t j
  rw [PairWindowSpec.vertexOwner,PairWindowSpec.vertexOwner,ite_eq_right (lt_irrefl _),ite_eq_right (lt_irrefl _),ite_eq_left rfl,ite_eq_left rfl,hU,hD]
  exact congrArg (fun p=>PrintedVertexOwner.sharedSplit p u) hP.symm

theorem PrintedRawPairSource.firstClassRawAnchor_forcedSingleton
    {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k r : Rank a) (hR : r.1=k.1+1)
    (s : Bool) (i : ℕ) {d : PrintedRawPairSource (a:=a)}
    (hd : d∈(PrintedLocalMatchCell.firstClass (pairRawParentKey P S k r s i)
      (P.classDigitRaw S k r hR s i).1.1).rawAnchors S P k (P.classDigitRaw S k r hR s i).2.1)
    (hSingleton : (!(P.privatePart d.side))=true) :
    (⟨s,r,i⟩ : PrintedRawPairSource (a:=a)).ForcedFirstSingleton S P k d := by
  have hF : k.1+1<a := hR ▸ r.2
  let r₀ : Rank a := ⟨k.1+1,hF⟩
  have he : r=r₀ := Subtype.ext hR
  subst r
  simp only [PrintedLocalMatchCell.rawAnchors,dite_eq_left hF] at hd
  obtain ⟨t,_,hd⟩ := List.mem_flatMap.mp hd
  split at hd
  · rename_i hT
    obtain ⟨j,rfl,hP,hC⟩ := PrintedRawPairSource.atPhysicalChild_fields S P k r₀ t _ _ hd
    refine ⟨rfl,rfl,hSingleton,?_⟩
    unfold PairWindowSpec.firstClassKey
    have hD := congrArg (printedChildAtFirst P k r₀ t rfl) hC
    rw [Equiv.apply_symm_apply] at hD
    apply Prod.ext hP.symm
    change firstSuccessorClassOwner (P.classDigitRaw S k r₀ hR s i)=
      firstSuccessorClassOwner (P.classDigitRaw S k r₀ hR t j)
    change P.classDigitRaw S k r₀ hR t j=_ at hD
    rw [hD]
    rfl
  · exact False.elim (List.not_mem_nil hd)

#print axioms PrintedRawPairSource.sharedSplitRawAnchor_sameOwner
#print axioms PrintedRawPairSource.firstClassRawAnchor_forcedSingleton

end
end InvariantsUniversality.Chapter4.Interval

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

private theorem atPhysicalChild_own_of_decode {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k r : Rank a) (s : Bool) (i : ℕ)
    {Z : Type} (E : (P.childAt k r s).Digit≃Z) (u : Z)
    (he : E (actualPairRankPosition S P k r s i).2=u) {d : PrintedRawPairSource (a:=a)}
    (hd : d∈PrintedRawPairSource.atPhysicalChild S P k r s
      (pairRawParentKey P S k r s i) (E.symm u)) :
    d=⟨s,r,i⟩ := by
  rw [←he,Equiv.symm_apply_apply] at hd
  exact PrintedRawPairSource.atPhysicalChild_own S P k r s i hd

theorem PrintedRawPairSource.firstMemberRawAnchor_own
    {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k r : Rank a) (hR : r.1=k.1+1)
    (s : Bool) (i : ℕ) (hInfty : (!(P.privatePart s))=false)
    {d : PrintedRawPairSource (a:=a)}
    (hd : let q := P.classDigitRaw S k r hR s i
      let p := pairRawParentKey P S k r s i
      let raw := classMemberRaw q.1.1 (fun b=> !(P.privatePart b)) s q.1.2.2 hInfty
      d∈(PrintedLocalMatchCell.firstMember s p q.1.1 q.2.1).rawAnchors S P k (raw.symm q.2.2)) :
    d=⟨s,r,i⟩ := by
  have hF : k.1+1<a := hR ▸ r.2
  let r₀ : Rank a := ⟨k.1+1,hF⟩
  have he : r=r₀ := Subtype.ext hR
  subst r
  let q := P.classDigitRaw S k r₀ hR s i
  let p := pairRawParentKey P S k r₀ s i
  let raw := classMemberRaw q.1.1 (fun b=> !(P.privatePart b)) s q.1.2.2 hInfty
  change d∈(PrintedLocalMatchCell.firstMember s p q.1.1 q.2.1).rawAnchors S P k (raw.symm q.2.2) at hd
  simp only [PrintedLocalMatchCell.rawAnchors,dite_eq_left hF,dite_eq_left q.1.2,
    dite_eq_left hInfty] at hd
  refine atPhysicalChild_own_of_decode S P k r₀ s i (printedChildAtFirst P k r₀ s hR) q rfl ?_
  have hQ : (⟨⟨q.1.1,q.1.2⟩,q.2.1,raw (raw.symm q.2.2)⟩ :
      FirstSuccessorChildDigit P.occurs (fun b=> !(P.privatePart b)) s)=q := by
    rw [Equiv.apply_symm_apply]
  rwa [hQ] at hd

theorem printedLocalChildReads_realAnchor_links {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (e d : PrintedRawPairSource (a:=a)) (c : PrintedLocalMatchCell a) (n : ℕ)
    (hc : (c,n)∈printedLocalChildReads P k e.rank e.side
      (pairRawParentKey P S k e.rank e.side e.index)
      (actualPairRankPosition S P k e.rank e.side e.index).2)
    (hd : d∈c.realAnchors S P k n) :
    (printedOwnerAndForcedSingletonClosure S P k).links e d := by
  rcases e with ⟨s,r,i⟩
  let p := pairRawParentKey P S k r s i
  let u := (actualPairRankPosition S P k r s i).2
  change (c,n)∈printedLocalChildReads P k r s p u at hc
  change PrintedRawPairSource.SameOwner S P k ⟨s,r,i⟩ d ∨
    PrintedRawPairSource.ForcedFirstSingleton S P k ⟨s,r,i⟩ d
  have own_of_same (h : d=(⟨s,r,i⟩ : PrintedRawPairSource (a:=a))) :
      PrintedRawPairSource.SameOwner S P k ⟨s,r,i⟩ d := by
    rw [h]
    exact ⟨rfl,rfl⟩
  by_cases h₀ : r.1<k.1
  · simp only [printedLocalChildReads,dite_eq_left h₀,List.mem_singleton] at hc
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hc
    exact Or.inl (PrintedRawPairSource.prefixRawAnchor_sameOwner S P k r h₀ s i hd)
  · by_cases h₁ : r=k
    · subst r
      let V := P.splitDigitRaw S k s i
      rw [printedLocalChildReads,dite_eq_right h₀,dite_eq_left rfl] at hc
      change (c,n)∈(match V.1 with
        | .inl j=>[(PrintedLocalMatchCell.shared p,j)]
        | .inr j=>[(PrintedLocalMatchCell.privateCell s p,j)]) at hc
      cases hV : V.1 with
      | inl j =>
        rw [hV] at hc
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hc)
        exact Or.inl (PrintedRawPairSource.sharedSplitRawAnchor_sameOwner S P k s i n hV hd)
      | inr j =>
        rw [hV] at hc
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hc)
        have hPriv : P.privatePart s=true := by
          have h := V.property
          rw [hV] at h
          exact h
        change d∈(PrintedLocalMatchCell.privateCell s p).rawAnchors S P k n at hd
        simp only [PrintedLocalMatchCell.rawAnchors,dite_eq_left hPriv] at hd
        exact Or.inl (own_of_same (atPhysicalChild_own_of_decode S P k k s i
          (printedChildAtSplit P k s) ⟨.inr n,hPriv⟩ (Subtype.ext hV) hd))
    · by_cases h₂ : r.1=k.1+1
      · let V := P.classDigitRaw S k r h₂ s i
        rw [printedLocalChildReads,dite_eq_right h₀,dite_eq_right h₁,dite_eq_left h₂] at hc
        change (c,n)∈(if hSide : (!(P.privatePart s))=true then
            [(PrintedLocalMatchCell.firstClass p V.1.1,V.2.1)]
          else [(PrintedLocalMatchCell.firstClass p V.1.1,V.2.1),
            (PrintedLocalMatchCell.firstMember s p V.1.1 V.2.1,
              (classMemberRaw V.1.1 (fun b=> !(P.privatePart b)) s V.1.2.2
                (Bool.eq_false_of_not_eq_true hSide)).symm V.2.2)]) at hc
        have hForced (he : c=PrintedLocalMatchCell.firstClass p V.1.1)
            (hn : n=V.2.1) :
            PrintedRawPairSource.ForcedFirstSingleton S P k ⟨s,r,i⟩ d := by
          subst c
          subst n
          have hR := List.mem_filter.mp hd
          exact PrintedRawPairSource.firstClassRawAnchor_forcedSingleton S P k r h₂ s i hR.1 hR.2
        by_cases hS : (!(P.privatePart s))=true
        · rw [dite_eq_left hS] at hc
          exact Or.inr (hForced (Prod.mk.inj (List.mem_singleton.mp hc)).1
            (Prod.mk.inj (List.mem_singleton.mp hc)).2)
        · rw [dite_eq_right hS] at hc
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
          rcases hc with hClass|hMember
          · exact Or.inr (hForced (Prod.mk.inj hClass).1 (Prod.mk.inj hClass).2)
          · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hMember
            exact Or.inl (own_of_same (PrintedRawPairSource.firstMemberRawAnchor_own S P k r h₂ s i
              (Bool.eq_false_of_not_eq_true hS) hd))
      · by_cases h₃ : r.1=k.1+2 ∧ P.extra s=true
        · let E := printedChildAtExtra P k r s h₃.1 h₃.2
          let V := E u
          rw [printedLocalChildReads,dite_eq_right h₀,dite_eq_right h₁,dite_eq_right h₂,dite_eq_left h₃] at hc
          change (c,n)∈[(PrintedLocalMatchCell.extraClass s p,V.1),
             (PrintedLocalMatchCell.extraMember s p V.1,V.2)] at hc
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
          rcases hc with hClass|hMember
          · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hClass
            exact False.elim (List.not_mem_nil hd)
          · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hMember
            have hF : k.1+2<a := h₃.1 ▸ r.2
            let r₀ : Rank a := ⟨k.1+2,hF⟩
            have e : r=r₀ := Subtype.ext h₃.1
            change d∈(PrintedLocalMatchCell.extraMember s p V.1).rawAnchors S P k V.2 at hd
            simp only [PrintedLocalMatchCell.rawAnchors,dite_eq_left hF,dite_eq_left h₃.2] at hd
            subst r
            exact Or.inl (own_of_same (atPhysicalChild_own_of_decode S P k r₀ s i E (V.1,V.2) rfl hd))
        · let E := printedChildAtPlain P k r s h₁ h₂ h₃
          rw [printedLocalChildReads,dite_eq_right h₀,dite_eq_right h₁,dite_eq_right h₂,dite_eq_right h₃] at hc
          change (c,n)∈[(PrintedLocalMatchCell.ordinary s r p,E u)] at hc
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hc)
          have hK : k.1<r.1 := lt_of_le_of_ne (le_of_not_gt h₀) (fun h=>h₁ (Subtype.ext h.symm))
          change d∈(PrintedLocalMatchCell.ordinary s r p).rawAnchors S P k (E u) at hd
          simp only [PrintedLocalMatchCell.rawAnchors,dite_eq_left (And.intro hK (And.intro h₂ h₃))] at hd
          exact Or.inl (own_of_same (atPhysicalChild_own_of_decode S P k r s i E (E u) rfl hd))

#print axioms printedLocalChildReads_realAnchor_links

end
end InvariantsUniversality.Chapter4.Interval

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

/-- Closed physical occupancy is maintained by exact trimming.
In particular, merely allocating a virtual class does not make
an infinite-side representative an occupied physical vertex. -/
theorem TypedPairFinitePackets.realOccupancy_preserved_exactTrim
    {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (B M D : TypedPairFinitePackets a) (hB : B.facts.Finite) (hD : D.facts.Finite)
    (Q : List (PrintedRawPairSource (a:=a))) (R : Finset (PrintedRawPairSource (a:=a)))
    (hFacts : D.facts=B.facts ∪ M.motionReadFacts (printedRawRosterReads S P k Q))
    (hold : B.realRawAnchors S P k hB⊆R)
    (hRequest : ∀ e∈Q,e∈R)
    (hClose : ∀ e∈R,∀ d,(printedOwnerAndForcedSingletonClosure S P k).links e d→d∈R) :
    D.realRawAnchors S P k hD⊆R := by
  intro d hd
  rcases (TypedPairFinitePackets.realRawAnchors_from_trim S P k B M D hB hD Q hFacts d).mp hd with
    he|⟨e,he,c,i,hRead,ha⟩
  · exact hold he
  · exact hClose e (hRequest e he) d (printedLocalChildReads_realAnchor_links S P k e d c i hRead ha)

#print axioms TypedPairFinitePackets.realOccupancy_preserved_exactTrim

end
end InvariantsUniversality.Chapter4.Interval


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

/-- Physical same-owner and forced-singleton closure can be checked on either
side of one completed motion. The hypothesis names the exact inverse roster,
not an arbitrary subset of target hits. -/
theorem PairWindowSpec.PhysicalPairMotion.rosterClosedRoles_iff
    {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {P : PairWindowSpec} {k : Rank a}
    (M : P.PhysicalPairMotion S k)
    (A R : Finset (PrintedRawPairSource (a:=a)))
    (hImage : ∀ d,d∈A ↔ d.motionImage M.side∈R) :
    ((∀ d∈A,∀ e,d.SameOwner S P k e→e∈A) ∧
      (∀ d∈A,∀ e,d.ForcedFirstSingleton S P k e→e∈A)) ↔
    ((∀ d∈R,∀ e,d.SameOwner S P k e→e∈R) ∧
      (∀ d∈R,∀ e,d.ForcedFirstSingleton S P k e→e∈R)) := by
  constructor
  · intro H
    constructor
    · intro d hd e he
      obtain ⟨d',rfl⟩ := PrintedRawPairSource.motionImage_surjective M.side d
      obtain ⟨e',rfl⟩ := PrintedRawPairSource.motionImage_surjective M.side e
      exact (hImage _).mp (H.1 d' ((hImage _).mpr hd) e' ((M.image_sameOwner_iff d' e').mp he))
    · intro d hd e he
      obtain ⟨d',rfl⟩ := PrintedRawPairSource.motionImage_surjective M.side d
      obtain ⟨e',rfl⟩ := PrintedRawPairSource.motionImage_surjective M.side e
      exact (hImage _).mp (H.2 d' ((hImage _).mpr hd) e'
        ((M.image_forcedFirstSingleton_iff d' e').mp he))
  · intro H
    constructor
    · intro d hd e he
      exact (hImage _).mpr (H.1 _ ((hImage _).mp hd) _ ((M.image_sameOwner_iff d e).mpr he))
    · intro d hd e he
      exact (hImage _).mpr (H.2 _ ((hImage _).mp hd) _ ((M.image_forcedFirstSingleton_iff d e).mpr he))

/-- An installed motion acts on the exact same finite roster as the pointwise
installed rank permutations, so the inverse roster used for trim inherits
physical alias and compelled-member closure. -/
theorem TypedPairFinitePackets.installedRoster_pullback_closed_roles
    {L : LadderSystem.{u}} {a : Ordinal.{u}} (S : PrintedSchedule L a)
    (P : PairWindowSpec) (k : Rank a) (gap : PrintedWidthTwo (L:=L) a)
    (C : TypedPairFinitePackets a) (A R : Finset (PrintedRawPairSource (a:=a)))
    (hImage : ∀ d,d∈A ↔ d.motionImage (C.installedReindex P S k)∈R)
    (hOwner : ∀ d∈R,∀ e,d.SameOwner S P k e→e∈R)
    (hSingleton : ∀ d∈R,∀ e,d.ForcedFirstSingleton S P k e→e∈R) :
    (∀ d∈A,∀ e,d.SameOwner S P k e→e∈A) ∧
    (∀ d∈A,∀ e,d.ForcedFirstSingleton S P k e→e∈A) :=
  ((C.installedMotion P S gap k).rosterClosedRoles_iff A R hImage).mpr ⟨hOwner,hSingleton⟩

/-- The actual list of source picks used by exact trim. It computes the
inverse image on the finite target, without any statement about picks
outside that finite roster. -/
theorem TypedPairFinitePackets.installedPickedSources_closed_roles
    {L : LadderSystem.{u}} {a : Ordinal.{u}} (S : PrintedSchedule L a)
    (P : PairWindowSpec) (k : Rank a) (gap : PrintedWidthTwo (L:=L) a)
    (C : TypedPairFinitePackets a) (R : Finset (PrintedRawPairSource (a:=a)))
    (pick : PrintedRawPairSource (a:=a) → PrintedRawPairSource (a:=a))
    (hPick : ∀ d∈R,(pick d).motionImage (C.installedReindex P S k)=d)
    (hOwner : ∀ d∈R,∀ e,d.SameOwner S P k e→e∈R)
    (hSingleton : ∀ d∈R,∀ e,d.ForcedFirstSingleton S P k e→e∈R) :
    let Q := R.toList.map pick
    (∀ d∈Q,∀ e,d.SameOwner S P k e→e∈Q) ∧
    (∀ d∈Q,∀ e,d.ForcedFirstSingleton S P k e→e∈Q) := by
  let F := C.installedReindex P S k
  have hImage (d : PrintedRawPairSource (a:=a)) : d∈R.image pick ↔ d.motionImage F∈R := by
    constructor
    · intro hd
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hd
      change (pick e).motionImage (C.installedReindex P S k)∈R
      rw [hPick e he]
      exact he
    · intro hd
      exact Finset.mem_image.mpr ⟨d.motionImage F,hd,
        PrintedRawPairSource.motionImage_injective F (hPick _ hd)⟩
  have H := C.installedRoster_pullback_closed_roles S P k gap (R.image pick) R hImage hOwner hSingleton
  simpa only [List.mem_map,Finset.mem_toList,Finset.mem_image] using H

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.TypedPairFinitePackets.installedPickedSources_closed_roles


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

namespace PrintedActualChartFiniteState
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {P : PairWindowSpec} {k : Rank a} {x : Bool→Diagram (printedDiagramSpec S)}
    {W : Bool→List (PrintedRawFiniteRead L S)} {A : Finset (PrintedRawPairSource (a:=a))}

def Clean (C : PrintedActualChartFiniteState P S k x
    (fun _=>printedIdReindexing (printedDiagramSpec S)) W A) : Prop :=
  ∀ d∈C.packet.realRawAnchors S P k C.finite,d.motionImage (C.packet.installedReindex P S k)∈A

theorem pickedSource_of_motionImage (C : PrintedActualChartFiniteState P S k x
    (fun _=>printedIdReindexing (printedDiagramSpec S)) W A)
    (d : PrintedRawPairSource (a:=a)) (h : d.motionImage (C.packet.installedReindex P S k)∈A) :
    C.pickedSource (d.motionImage (C.packet.installedReindex P S k))=d :=
  (PrintedRawPairSource.motionImage_injective (C.packet.installedReindex P S k))
    (C.installed_pickedSource _ h)

theorem image_eq_on_held (C : PrintedActualChartFiniteState P S k x
    (fun _=>printedIdReindexing (printedDiagramSpec S)) W A)
    {D : Finset (PrintedRawPairSource (a:=a))}
    (E : PrintedActualChartFiniteState P S k x
      (fun _=>printedIdReindexing (printedDiagramSpec S)) W D)
    (hEC : E.packet.Includes C.packet) (d : PrintedRawPairSource (a:=a))
    (hd : d.motionImage (C.packet.installedReindex P S k)∈A) :
    d.motionImage (E.packet.installedReindex P S k)=d.motionImage (C.packet.installedReindex P S k) := by
  let e := d.motionImage (C.packet.installedReindex P S k)
  have he : C.pickedSource e=d := C.pickedSource_of_motionImage d hd
  have hs := C.placed d.side d.rank e.index hd E.packet hEC
  have hi := congrArg PrintedRawPairSource.index he
  change C.pick d.side d.rank e.index=d.index at hi
  change (E.packet.installedReindex P S k d.side).perm d.rank (C.pick d.side d.rank e.index)=e.index at hs
  rw [hi] at hs
  exact congrArg (fun j=>(⟨d.side,d.rank,j⟩ : PrintedRawPairSource)) hs

/-- Trimming does not modify the selected source digits. Its remaining
physically occupied endpoints are precisely the chosen finite roster. -/
theorem trimClean (C : PrintedActualChartFiniteState P S k x
    (fun _=>printedIdReindexing (printedDiagramSpec S)) W A)
    (gap : PrintedWidthTwo (L:=L) a)
    (B : TypedPairFinitePackets a) (hCB : C.packet.Includes B) (hB : B.facts.Finite)
    (hOldImage : ∀ d∈B.realRawAnchors S P k hB,d.motionImage (C.packet.installedReindex P S k)∈A)
    (hO : ∀ d∈A,∀ e,d.SameOwner S P k e→e∈A)
    (hS : ∀ d∈A,∀ e,d.ForcedFirstSingleton S P k e→e∈A)
    (hP : ∀ d∈A,∀ p : ParentSpec d.rank,(scheduleNode S d.rank).parent=some p →
        ⟨d.side,p.rank.1,p.parent d.index⟩∈A) :
    ∃ E : PrintedActualChartFiniteState P S k x
      (fun _=>printedIdReindexing (printedDiagramSpec S)) W A,
      E.packet.Includes B ∧ E.pick=C.pick ∧ E.Clean ∧
      E.packet.facts=B.facts ∪ C.packet.motionReadFacts (printedRawRosterReads S P k (A.toList.map C.pickedSource)) := by
  let Q := A.toList.map C.pickedSource
  have hOld : B.realRawAnchors S P k hB⊆Q.toFinset := by
    intro d hd
    apply List.mem_toFinset.mpr
    exact List.mem_map.mpr ⟨d.motionImage (C.packet.installedReindex P S k),
      Finset.mem_toList.mpr (hOldImage d hd),C.pickedSource_of_motionImage d (hOldImage d hd)⟩
  obtain ⟨hOwn,hSing⟩ := C.packet.installedPickedSources_closed_roles S P k gap A C.pickedSource
    C.installed_pickedSource hO hS
  have hClose : ∀ d∈Q,∀ e,(printedOwnerAndForcedSingletonClosure S P k).links d e→e∈Q := by
    intro d hd e h
    exact h.elim (hOwn d hd e) (hSing d hd e)
  obtain ⟨E,hE,hPick,hFacts⟩ := C.trimToPhysicalRoster B hCB hB hP
  have hExact := TypedPairFinitePackets.realOccupancy_preserved_exactTrim S P k B C.packet E.packet
    hB E.finite Q Q.toFinset hFacts hOld (fun _ h=>List.mem_toFinset.mpr h)
    (fun e he d hd=>List.mem_toFinset.mpr (hClose e (List.mem_toFinset.mp he) d hd))
  refine ⟨E,hE,hPick,?_,hFacts⟩
  intro d hd
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hExact hd))
  have hEq : C.pickedSource e=E.pickedSource e := by
    unfold pickedSource
    rw [hPick]
  rw [hEq,E.installed_pickedSource e (Finset.mem_toList.mp he)]
  exact Finset.mem_toList.mp he

end PrintedActualChartFiniteState

namespace PrintedPairedChronologicalBlueprint
open PrintedChartSlotDemand
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {P : PairWindowSpec} {k : Rank a} {x : Bool→Diagram (printedDiagramSpec S)}
    {B : TypedPairFinitePackets a} {U : Set (P.ExactPairChart S k)}

theorem trim_ordinary_step (T : PrintedPairedChronologicalBlueprint S P k x B U)
    (gap : PrintedWidthTwo (L:=L) a) (n : Fin T.order.length) (C : T.Stage n.1)
    (hC : C.Clean) (D : T.Stage (n.1+1)) (hDC : D.packet.Includes C.packet) :
    ∃ E : T.Stage (n.1+1),E.packet.Includes C.packet ∧ E.pick=D.pick ∧ E.Clean := by
  obtain ⟨hO,hS,hP⟩ := T.active_closed (n.1+1)
  have hOld : ∀ d∈C.packet.realRawAnchors S P k C.finite,
      d.motionImage (D.packet.installedReindex P S k)∈T.active (n.1+1) := by
    intro d hd
    rw [C.image_eq_on_held D hDC d (hC d hd)]
    exact placedThrough_step_mono S P k T.R T.A T.order n.1 n.2 (hC d hd)
  obtain ⟨E,hE,hPick,hClean,_⟩ := D.trimClean gap C.packet hDC C.finite hOld hO hS hP
  exact ⟨E,hE,hPick,hClean⟩

end PrintedPairedChronologicalBlueprint
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedActualChartFiniteState.trimClean
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPairedChronologicalBlueprint.trim_ordinary_step


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem PrintedLocalMatchCell.extraClass_rawRepresentative
    {L : LadderSystem.{u}} {a : Ordinal.{u}} (S : PrintedSchedule L a)
    (P : PairWindowSpec) (k r : Rank a) (hr : r.1=k.1+2)
    (b : Bool) (hb : P.extra b=true) (w : (scheduleNode S r).physicalParent) (i : ℕ) :
    let p := (scheduleNode S r).physicalParentCode w
    ∃ v : ℕ, (⟨b,r,v⟩ : PrintedRawPairSource (a:=a))∈
        (PrintedLocalMatchCell.extraClass (a:=a) b p).rawAnchors S P k i ∧
      P.extraClassKey S k r hr b hb v=(p,i) := by
  have hRank : k.1+2<a := hr ▸ r.2
  have hR : r=⟨k.1+2,hRank⟩ := Subtype.ext hr
  subst r
  let r : Rank a := ⟨k.1+2,hRank⟩
  let p := (scheduleNode S r).physicalParentCode w
  let q := actualPairRankPosition S P k r b
  let C := printedChildAtExtra P k r b rfl hb
  let d := C.symm (i,0)
  let v := q.symm (w,d)
  have hQ : q v=(w,d) := q.apply_symm_apply _
  have hParent : pairRawParentKey P S k r b v=p := by
    change (scheduleNode S r).physicalParentCode (q v).1=p
    rw [hQ]
  have hDigit : P.extraDigitRaw S k r rfl b hb v=(i,0) := by
    change C (q v).2=(i,0)
    rw [hQ,Equiv.apply_symm_apply]
  refine ⟨v,?_,Prod.ext hParent (congrArg Prod.fst hDigit)⟩
  change (⟨b,r,v⟩ : PrintedRawPairSource (a:=a))∈
    (PrintedLocalMatchCell.extraClass (a:=a) b p).rawAnchors S P k i
  simpa only [PrintedLocalMatchCell.rawAnchors,dite_eq_left hRank,dite_eq_left hb] using
    (PrintedRawPairSource.atPhysicalChild_mk_iff S P k r b p v d).mpr
      ⟨hParent,congrArg Prod.snd hQ⟩

/-- Every already matched *physical* extra class has a raw representative
in the initial target roster. This is a class witness (not a promise that
an arbitrary prescribed member has already been placed). -/
theorem PrintedPacketAnchorFreeze.oldExtraClass_targetRepresentative
    {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {P : PairWindowSpec} {k : Rank a} {B : TypedPairFinitePackets a} {hB : B.facts.Finite}
    {A : Finset (PrintedRawPairSource (a:=a))}
    (F : PrintedPacketAnchorFreeze S P k B hB A) (gap : PrintedWidthTwo (L:=L) a)
    (r : Rank a) (hr : r.1=k.1+2) (b : Bool) (hb : P.extra b=true) (j : ℕ)
    (hOld : (P.extraClassKey S k r hr b hb j).2 ∈
      (B.extraClasses b (pairRawParentKey P S k r b (((B.installedReindex P S k b).perm r).symm j))).range) :
    ∃ v : ℕ,(⟨b,r,v⟩ : PrintedRawPairSource (a:=a))∈F.targetRoster ∧
      P.extraClassKey S k r hr b hb v=P.extraClassKey S k r hr b hb j := by
  let G := (B.installedReindex P S k b).perm r
  let s := G.symm j
  let w := (actualPairRankPosition S P k r b s).1
  let p := (scheduleNode S r).physicalParentCode w
  let M := B.extraClasses b p
  let i := (P.extraClassKey S k r hr b hb s).2
  let t := (P.extraClassKey S k r hr b hb j).2
  have hGs : G s=j := G.apply_symm_apply _
  have hMt : M.perm i=t := by
    change (B.extraClasses b (pairRawParentKey P S k r b s)).perm
      (P.extraDigitRaw S k r hr b hb s).1=(P.extraDigitRaw S k r hr b hb j).1
    rw [← hGs,B.extra_read]
    rfl
  have hO : t∈M.range := hOld
  obtain ⟨⟨i',t'⟩,hf,he⟩ := Finset.mem_image.mp hO
  change t'=t at he
  subst t'
  have hm : i'=i := M.perm.injective ((M.perm_matches hf).trans hMt.symm)
  subst i'
  obtain ⟨u,hu,hClass⟩ := PrintedLocalMatchCell.extraClass_rawRepresentative S P k r hr b hb w i
  have hU : (⟨b,r,u⟩ : PrintedRawPairSource (a:=a))∈F.roster :=
    F.contains (Finset.mem_union_right _ (B.rawAnchors_of_fact S P k hB (.extraClass b p) i t _ hf hu))
  have hK : P.extraClassKey S k r hr b hb u=P.extraClassKey S k r hr b hb s := hClass
  have hK' := (B.extraKey_iff P S gap k r hr b hb u s).mpr hK
  refine ⟨G u,Finset.mem_image.mpr ⟨⟨b,r,u⟩,hU,rfl⟩,?_⟩
  exact hK'.trans (congrArg (P.extraClassKey S k r hr b hb) hGs)

theorem PrintedLocalMatchCell.firstClass_rawRepresentative
    {L : LadderSystem.{u}} {a : Ordinal.{u}} (S : PrintedSchedule L a)
    (P : PairWindowSpec) (k r : Rank a) (hr : r.1=k.1+1)
    (b : Bool) (K : ActiveClassKind P.occurs b) (w : (scheduleNode S r).physicalParent) (i : ℕ) :
    let p := (scheduleNode S r).physicalParentCode w
    ∃ v : ℕ, (⟨b,r,v⟩ : PrintedRawPairSource (a:=a))∈
        (PrintedLocalMatchCell.firstClass (a:=a) p K.1).rawAnchors S P k i ∧
      P.firstClassKey S k r hr b v=(p,K.1,i) := by
  have hRank : k.1+1<a := hr ▸ r.2
  have hR : r=⟨k.1+1,hRank⟩ := Subtype.ext hr
  subst r
  let r : Rank a := ⟨k.1+1,hRank⟩
  let p := (scheduleNode S r).physicalParentCode w
  let q := actualPairRankPosition S P k r b
  let C := printedChildAtFirst P k r b rfl
  let d := C.symm ⟨K,i,printedFirstRepresentative P b K⟩
  let v := q.symm (w,d)
  have hQ : q v=(w,d) := q.apply_symm_apply _
  have hParent : pairRawParentKey P S k r b v=p := by
    change (scheduleNode S r).physicalParentCode (q v).1=p
    rw [hQ]
  have hDigit : P.classDigitRaw S k r rfl b v=⟨K,i,printedFirstRepresentative P b K⟩ := by
    change C (q v).2=_
    rw [hQ,Equiv.apply_symm_apply]
  refine ⟨v,?_,?_⟩
  · have hMem : (⟨b,r,v⟩ : PrintedRawPairSource (a:=a))∈
        PrintedRawPairSource.atPhysicalChild S P k r b p d :=
      (PrintedRawPairSource.atPhysicalChild_mk_iff S P k r b p v d).mpr
        ⟨hParent,congrArg Prod.snd hQ⟩
    change (⟨b,r,v⟩ : PrintedRawPairSource (a:=a))∈
      (PrintedLocalMatchCell.firstClass (a:=a) p K.1).rawAnchors S P k i
    simp only [PrintedLocalMatchCell.rawAnchors,dite_eq_left hRank,List.mem_flatMap]
    refine ⟨b,by cases b <;> simp,?_⟩
    rw [dite_eq_left K.2]
    exact hMem
  · unfold PairWindowSpec.firstClassKey
    rw [hDigit]
    exact Prod.ext hParent rfl

/-- For a physically active first class, an old matching of its class
index (not its raw member) supplies a representative in the same old
target roster. The target sibling may be a different raw member. -/
theorem PrintedPacketAnchorFreeze.oldFirstClass_targetRepresentative
    {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {P : PairWindowSpec} {k : Rank a} {B : TypedPairFinitePackets a} {hB : B.facts.Finite}
    {A : Finset (PrintedRawPairSource (a:=a))}
    (F : PrintedPacketAnchorFreeze S P k B hB A) (gap : PrintedWidthTwo (L:=L) a)
    (r : Rank a) (hr : r.1=k.1+1) (b : Bool) (j : ℕ)
    (hOld :
      let u := ((B.installedReindex P S k b).perm r).symm j
      (P.firstClassKey S k r hr b j).2.2 ∈
        (B.firstClasses (pairRawParentKey P S k r b u) (P.firstClassKey S k r hr b u).2.1).range) :
    ∃ v : ℕ,(⟨b,r,v⟩ : PrintedRawPairSource (a:=a))∈F.targetRoster ∧
      P.firstClassKey S k r hr b v=P.firstClassKey S k r hr b j := by
  let G := (B.installedReindex P S k b).perm r
  let s := G.symm j
  let w := (actualPairRankPosition S P k r b s).1
  let p := (scheduleNode S r).physicalParentCode w
  let K := (P.classDigitRaw S k r hr b s).1
  let M := B.firstClasses p K.1
  let i := (P.firstClassKey S k r hr b s).2.2
  let t := (P.firstClassKey S k r hr b j).2.2
  have hGs : G s=j := G.apply_symm_apply _
  have hMt : M.perm i=t := by
    change M.perm i=(firstSuccessorClassOwner (P.classDigitRaw S k r hr b j)).2
    rw [← hGs,B.first_read,typedClassChildPermutation_tracks_class]
    rfl
  have hO : t∈M.range := hOld
  obtain ⟨⟨i',t'⟩,hf,he⟩ := Finset.mem_image.mp hO
  change t'=t at he
  subst t'
  have hm : i'=i := M.perm.injective ((M.perm_matches hf).trans hMt.symm)
  subst i'
  obtain ⟨u,hu,hClass⟩ := PrintedLocalMatchCell.firstClass_rawRepresentative S P k r hr b K w i
  have hU : (⟨b,r,u⟩ : PrintedRawPairSource (a:=a))∈F.roster :=
    F.contains (Finset.mem_union_right _ (B.rawAnchors_of_fact S P k hB (.firstClass p K.1) i t _ hf hu))
  have hK : P.firstClassKey S k r hr b u=P.firstClassKey S k r hr b s := hClass
  have hK' := (B.firstKey_iff P S gap k r hr b b u s).mpr hK
  refine ⟨G u,Finset.mem_image.mpr ⟨⟨b,r,u⟩,hU,rfl⟩,?_⟩
  exact hK'.trans (congrArg (P.firstClassKey S k r hr b) hGs)

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPacketAnchorFreeze.oldExtraClass_targetRepresentative
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPacketAnchorFreeze.oldFirstClass_targetRepresentative


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

namespace PrintedPacketAnchorFreeze

variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {P : PairWindowSpec} {k : Rank a} {B : TypedPairFinitePackets a}
    {hB : B.facts.Finite} {A : Finset (PrintedRawPairSource (a:=a))}

/-- Freeze holds in an arbitrary later extension, regardless of which
completion was used for other members of the same class. -/
theorem later_motionImage_eq
    (F : PrintedPacketAnchorFreeze S P k B hB A) (C : TypedPairFinitePackets a)
    (hC : C.Includes F.C) (d : PrintedRawPairSource (a:=a)) (hd : d∈F.roster) :
    d.motionImage (C.installedReindex P S k)=d.motionImage (B.installedReindex P S k) :=
  congrArg (fun j=>(⟨d.side,d.rank,j⟩ : PrintedRawPairSource (a:=a))) (F.stable d hd C hC)

/-- A literal old first-class fact supplies a physical target representative
for the class of any source member under the later installed motion. The
target index of that arbitrary member need not be its earlier installed
index; only the representative is frozen. -/
theorem oldFirstClass_targetRepresentative_of_placements
    (F : PrintedPacketAnchorFreeze S P k B hB A) (gap : PrintedWidthTwo (L:=L) a)
    (C : TypedPairFinitePackets a)
    (hPlaced : ∀ d∈F.roster,d.motionImage (C.installedReindex P S k)=
      d.motionImage (B.installedReindex P S k))
    (r : Rank a) (hr : r.1=k.1+1) (b : Bool) (u t : ℕ)
    (hOld : ((P.firstClassKey S k r hr b u).2.2,t)∈
      (B.firstClasses (pairRawParentKey P S k r b u) (P.firstClassKey S k r hr b u).2.1).graph) :
    ∃ v : ℕ,(⟨b,r,v⟩ : PrintedRawPairSource (a:=a))∈F.targetRoster ∧
      P.firstClassKey S k r hr b v=
        P.firstClassKey S k r hr b ((C.installedReindex P S k b).perm r u) := by
  let w := (actualPairRankPosition S P k r b u).1
  let p := (scheduleNode S r).physicalParentCode w
  let K := (P.classDigitRaw S k r hr b u).1
  let i := (P.firstClassKey S k r hr b u).2.2
  obtain ⟨v,hv,hKey⟩ := PrintedLocalMatchCell.firstClass_rawRepresentative S P k r hr b K w i
  let d : PrintedRawPairSource (a:=a) := ⟨b,r,v⟩
  have hD : d∈F.roster :=
    F.contains (Finset.mem_union_right _ (B.rawAnchors_of_fact S P k hB (.firstClass p K.1) i t d hOld hv))
  have hKey' : P.firstClassKey S k r hr b v=P.firstClassKey S k r hr b u := hKey
  have hMoved := (C.firstKey_iff P S gap k r hr b b v u).mpr hKey'
  have hStable := congrArg PrintedRawPairSource.index (hPlaced d hD)
  change (C.installedReindex P S k b).perm r v=(B.installedReindex P S k b).perm r v at hStable
  rw [hStable] at hMoved
  exact ⟨_,Finset.mem_image.mpr ⟨d,hD,rfl⟩,hMoved⟩

/-- The analogous statement for the side-tagged extra classes. The old
fact is read in its original source parent cell, not the representative
side's arbitrarily completed target parent cell. -/
theorem oldExtraClass_targetRepresentative_of_placements
    (F : PrintedPacketAnchorFreeze S P k B hB A) (gap : PrintedWidthTwo (L:=L) a)
    (C : TypedPairFinitePackets a)
    (hPlaced : ∀ d∈F.roster,d.motionImage (C.installedReindex P S k)=
      d.motionImage (B.installedReindex P S k))
    (r : Rank a) (hr : r.1=k.1+2) (b : Bool) (hb : P.extra b=true) (u t : ℕ)
    (hOld : ((P.extraClassKey S k r hr b hb u).2,t)∈
      (B.extraClasses b (pairRawParentKey P S k r b u)).graph) :
    ∃ v : ℕ,(⟨b,r,v⟩ : PrintedRawPairSource (a:=a))∈F.targetRoster ∧
      P.extraClassKey S k r hr b hb v=
        P.extraClassKey S k r hr b hb ((C.installedReindex P S k b).perm r u) := by
  let w := (actualPairRankPosition S P k r b u).1
  let p := (scheduleNode S r).physicalParentCode w
  let i := (P.extraClassKey S k r hr b hb u).2
  obtain ⟨v,hv,hKey⟩ := PrintedLocalMatchCell.extraClass_rawRepresentative S P k r hr b hb w i
  let d : PrintedRawPairSource (a:=a) := ⟨b,r,v⟩
  have hD : d∈F.roster :=
    F.contains (Finset.mem_union_right _ (B.rawAnchors_of_fact S P k hB (.extraClass b p) i t d hOld hv))
  have hKey' : P.extraClassKey S k r hr b hb v=P.extraClassKey S k r hr b hb u := hKey
  have hMoved := (C.extraKey_iff P S gap k r hr b hb v u).mpr hKey'
  have hStable := congrArg PrintedRawPairSource.index (hPlaced d hD)
  change (C.installedReindex P S k b).perm r v=(B.installedReindex P S k b).perm r v at hStable
  rw [hStable] at hMoved
  exact ⟨_,Finset.mem_image.mpr ⟨d,hD,rfl⟩,hMoved⟩

theorem oldFirstClass_targetRepresentative_later
    (F : PrintedPacketAnchorFreeze S P k B hB A) (gap : PrintedWidthTwo (L:=L) a)
    (C : TypedPairFinitePackets a) (hC : C.Includes F.C)
    (r : Rank a) (hr : r.1=k.1+1) (b : Bool) (u t : ℕ)
    (hOld : ((P.firstClassKey S k r hr b u).2.2,t)∈
      (B.firstClasses (pairRawParentKey P S k r b u) (P.firstClassKey S k r hr b u).2.1).graph) :
    ∃ v : ℕ,(⟨b,r,v⟩ : PrintedRawPairSource (a:=a))∈F.targetRoster ∧
      P.firstClassKey S k r hr b v=
        P.firstClassKey S k r hr b ((C.installedReindex P S k b).perm r u) :=
  F.oldFirstClass_targetRepresentative_of_placements gap C (F.later_motionImage_eq C hC) r hr b u t hOld

theorem oldExtraClass_targetRepresentative_later
    (F : PrintedPacketAnchorFreeze S P k B hB A) (gap : PrintedWidthTwo (L:=L) a)
    (C : TypedPairFinitePackets a) (hC : C.Includes F.C)
    (r : Rank a) (hr : r.1=k.1+2) (b : Bool) (hb : P.extra b=true) (u t : ℕ)
    (hOld : ((P.extraClassKey S k r hr b hb u).2,t)∈
      (B.extraClasses b (pairRawParentKey P S k r b u)).graph) :
    ∃ v : ℕ,(⟨b,r,v⟩ : PrintedRawPairSource (a:=a))∈F.targetRoster ∧
      P.extraClassKey S k r hr b hb v=
        P.extraClassKey S k r hr b hb ((C.installedReindex P S k b).perm r u) :=
  F.oldExtraClass_targetRepresentative_of_placements gap C (F.later_motionImage_eq C hC) r hr b hb u t hOld

end PrintedPacketAnchorFreeze
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPacketAnchorFreeze.oldFirstClass_targetRepresentative_later
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedPacketAnchorFreeze.oldExtraClass_targetRepresentative_later


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000

theorem printedLocalChildReads_firstClass_source {a : Ordinal.{u}}
    (P : PairWindowSpec) (k r : Rank a) (s : Bool) (p p' : ℕ) (K : SplitClassKind)
    (u : (P.childAt k r s).Digit) (i : ℕ)
    (h : (PrintedLocalMatchCell.firstClass (a:=a) p' K,i)∈printedLocalChildReads P k r s p u) :
    ∃ h₂ : r.1=k.1+1, let d := printedChildAtFirst P k r s h₂ u
      (p,d.1.1,d.2.1)=(p',K,i) := by
  unfold printedLocalChildReads at h
  split at h
  · simp at h
  · split at h
    · dsimp only at h
      split at h <;> simp at h
    · split at h
      · rename_i h₂
        let d := printedChildAtFirst P k r s h₂ u
        let g : PrintedLocalMatchCell a×ℕ := (.firstClass p d.1.1,d.2.1)
        have E : (PrintedLocalMatchCell.firstClass (a:=a) p' K,i)=g := by
          change (PrintedLocalMatchCell.firstClass (a:=a) p' K,i)∈
            (if hs : (!(P.privatePart s))=true then [g] else
              [g,(.firstMember s p d.1.1 d.2.1,
                (classMemberRaw d.1.1 (fun b=> !(P.privatePart b)) s d.1.2.2
                  (Bool.eq_false_of_not_eq_true hs)).symm d.2.2)]) at h
          split at h
          · exact List.mem_singleton.mp h
          · rcases List.mem_cons.mp h with eq|bad
            · exact eq
            · have bad := congrArg Prod.fst (List.mem_singleton.mp bad)
              cases bad
        obtain ⟨H,H'⟩ := Prod.mk.inj E
        obtain ⟨eqP,eqK⟩ := PrintedLocalMatchCell.firstClass.inj H
        exact ⟨h₂,Prod.ext eqP.symm (Prod.ext eqK.symm H'.symm)⟩
      · split at h <;> simp at h

theorem printedLocalChildReads_extraClass_source {a : Ordinal.{u}}
    (P : PairWindowSpec) (k r : Rank a) (b s : Bool) (p p' : ℕ)
    (u : (P.childAt k r s).Digit) (i : ℕ)
    (h : (PrintedLocalMatchCell.extraClass (a:=a) b p',i)∈printedLocalChildReads P k r s p u) :
    ∃ h₃ : r.1=k.1+2 ∧ P.extra s=true, let d := printedChildAtExtra P k r s h₃.1 h₃.2 u
      s=b ∧ (p,d.1)=(p',i) := by
  unfold printedLocalChildReads at h
  split at h
  · simp at h
  · split at h
    · dsimp only at h
      split at h <;> simp at h
    · split at h
      · dsimp only at h
        split at h <;> simp at h
      · split at h
        · rename_i h₃
          let d := printedChildAtExtra P k r s h₃.1 h₃.2 u
          change (PrintedLocalMatchCell.extraClass (a:=a) b p',i)∈
            [(.extraClass s p,d.1),(.extraMember s p d.1,d.2)] at h
          rcases List.mem_cons.mp h with eq|bad
          · obtain ⟨H,H'⟩ := Prod.mk.inj eq
            obtain ⟨eqS,eqP⟩ := PrintedLocalMatchCell.extraClass.inj H
            exact ⟨h₃,eqS.symm,Prod.ext eqP.symm H'.symm⟩
          · have bad := congrArg Prod.fst (List.mem_singleton.mp bad)
            cases bad
        · simp at h

/-- A new first-class fact in the exact freeze union came from a genuine
physical raw row of the frozen roster. Its transported row has the very
class kind and class image specified by the recorded fact. -/
theorem TypedPairFinitePackets.newFrozenFirstClass_has_actualRow
    {L : LadderSystem.{u}} {a : Ordinal.{u}} (S : PrintedSchedule L a)
    (P : PairWindowSpec) (k : Rank a) (B M C : TypedPairFinitePackets a)
    (Q : List (PrintedRawPairSource (a:=a)))
    (hFacts : C.facts=B.facts ∪ M.motionReadFacts (printedRawRosterReads S P k Q))
    (p : ℕ) (K : SplitClassKind) (i j : ℕ)
    (h : (.firstClass p K,i,j)∈C.facts) (hNew : (.firstClass p K,i,j)∉B.facts) :
    ∃ d∈Q, ∃ hr : d.rank.1=k.1+1,
      P.firstClassKey S k d.rank hr d.side d.index=(p,K,i) ∧
      (P.firstClassKey S k d.rank hr d.side
        ((M.installedReindex P S k d.side).perm d.rank d.index)).2=(K,j) := by
  rw [hFacts] at h
  rcases h with h|⟨h,dst⟩
  · exact (hNew h).elim
  obtain ⟨d,hd,hl⟩ := List.mem_flatMap.mp h
  obtain ⟨hr,hs⟩ := printedLocalChildReads_firstClass_source P k d.rank d.side _ p K _ i hl
  have hSeed : P.firstClassKey S k d.rank hr d.side d.index=(p,K,i) := hs
  refine ⟨d,hd,hr,hSeed,?_⟩
  have hp : pairRawParentKey P S k d.rank d.side d.index=p := congrArg Prod.fst hSeed
  have hk : (P.classDigitRaw S k d.rank hr d.side d.index).1.1=K :=
    congrArg (fun z : PrintedFirstClassKey=>z.2.1) hSeed
  have hi : (P.classDigitRaw S k d.rank hr d.side d.index).2.1=i :=
    congrArg (fun z : PrintedFirstClassKey=>z.2.2) hSeed
  change firstSuccessorClassOwner (P.classDigitRaw S k d.rank hr d.side
    ((M.installedReindex P S k d.side).perm d.rank d.index))=(K,j)
  rw [M.first_read,typedClassChildPermutation_tracks_class,hp,hi,hk]
  exact Prod.ext rfl dst.symm

/-- The same exact footprint implication for a confined extra class. In
particular, no representative is taken from an unrelated key or side. -/
theorem TypedPairFinitePackets.newFrozenExtraClass_has_actualRow
    {L : LadderSystem.{u}} {a : Ordinal.{u}} (S : PrintedSchedule L a)
    (P : PairWindowSpec) (k : Rank a) (B M C : TypedPairFinitePackets a)
    (Q : List (PrintedRawPairSource (a:=a)))
    (hFacts : C.facts=B.facts ∪ M.motionReadFacts (printedRawRosterReads S P k Q))
    (b : Bool) (p i j : ℕ)
    (h : (.extraClass b p,i,j)∈C.facts) (hNew : (.extraClass b p,i,j)∉B.facts) :
    ∃ d∈Q, ∃ hr : d.rank.1=k.1+2, ∃ hb : P.extra d.side=true,
      d.side=b ∧ P.extraClassKey S k d.rank hr d.side hb d.index=(p,i) ∧
      (P.extraClassKey S k d.rank hr d.side hb
        ((M.installedReindex P S k d.side).perm d.rank d.index)).2=j := by
  rw [hFacts] at h
  rcases h with h|⟨h,dst⟩
  · exact (hNew h).elim
  obtain ⟨d,hd,hl⟩ := List.mem_flatMap.mp h
  obtain ⟨⟨hr,hb⟩,hSide,hs⟩ := printedLocalChildReads_extraClass_source P k d.rank b d.side _ p _ i hl
  have hSeed : P.extraClassKey S k d.rank hr d.side hb d.index=(p,i) := hs
  refine ⟨d,hd,hr,hb,hSide,hSeed,?_⟩
  have hp : pairRawParentKey P S k d.rank d.side d.index=p := congrArg Prod.fst hSeed
  have hi : (P.extraDigitRaw S k d.rank hr d.side hb d.index).1=i :=
    congrArg Prod.snd hSeed
  change (P.extraDigitRaw S k d.rank hr d.side hb
    ((M.installedReindex P S k d.side).perm d.rank d.index)).1=j
  rw [M.extra_read,hp]
  change (M.extraClasses d.side p).perm (P.extraDigitRaw S k d.rank hr d.side hb d.index).1=j
  rw [hi,hSide]
  exact dst.symm

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.TypedPairFinitePackets.newFrozenFirstClass_has_actualRow
#print axioms InvariantsUniversality.Chapter4.Interval.TypedPairFinitePackets.newFrozenExtraClass_has_actualRow


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

namespace PrintedActualChartFiniteState
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {P : PairWindowSpec} {k : Rank a} {x : Bool→Diagram (printedDiagramSpec S)}
    {W : Bool→List (PrintedRawFiniteRead L S)} {A : Finset (PrintedRawPairSource (a:=a))}

/-- At every physically active target, the recorded inverse pick is unique.
Consequently two states with the same pick function have identical forward
images on the source inverse roster. Their packets need not extend one
another. -/
theorem motionImage_eq_of_target_mem_of_samePick
    (C E : PrintedActualChartFiniteState P S k x
      (fun _=>printedIdReindexing (printedDiagramSpec S)) W A)
    (hPick : E.pick=C.pick) (d : PrintedRawPairSource (a:=a))
    (hd : d.motionImage (C.packet.installedReindex P S k)∈A) :
    d.motionImage (E.packet.installedReindex P S k)=
      d.motionImage (C.packet.installedReindex P S k) := by
  rcases d with ⟨b,r,i⟩
  let G := (C.packet.installedReindex P S k b).perm r
  let H := (E.packet.installedReindex P S k b).perm r
  let j := G i
  change (⟨b,r,j⟩ : PrintedRawPairSource (a:=a))∈A at hd
  have hc := C.placed b r j hd C.packet (fun _=>Finset.Subset.refl _)
  have he := E.placed b r j hd E.packet (fun _=>Finset.Subset.refl _)
  change G (C.pick b r j)=j at hc
  change H (E.pick b r j)=j at he
  have hi : C.pick b r j=i := G.injective hc
  rw [hPick,hi] at he
  exact congrArg (fun v=>(⟨b,r,v⟩ : PrintedRawPairSource (a:=a))) he

/-- In particular, exact trimming with the same picks retains the frozen B
image on its complete old source roster, even if trimming removed optional
local graph facts of the donor. -/
theorem samePick_preserves_frozenPlacements
    (C E : PrintedActualChartFiniteState P S k x
      (fun _=>printedIdReindexing (printedDiagramSpec S)) W A)
    (hPick : E.pick=C.pick)
    {B : TypedPairFinitePackets a} {hB : B.facts.Finite}
    {A₀ : Finset (PrintedRawPairSource (a:=a))}
    (F : PrintedPacketAnchorFreeze S P k B hB A₀)
    (hCF : C.packet.Includes F.C) (hA : F.targetRoster⊆A) :
    ∀ d∈F.roster,d.motionImage (E.packet.installedReindex P S k)=
        d.motionImage (B.installedReindex P S k) := by
  intro d hd
  have hc : d.motionImage (C.packet.installedReindex P S k)=
      d.motionImage (B.installedReindex P S k) :=
    congrArg (fun v=>(⟨d.side,d.rank,v⟩ : PrintedRawPairSource (a:=a))) (F.stable d hd C.packet hCF)
  have hR : d.motionImage (C.packet.installedReindex P S k)∈A := by
    rw [hc]
    exact hA (Finset.mem_image.mpr ⟨d,hd,rfl⟩)
  exact (C.motionImage_eq_of_target_mem_of_samePick E hPick d hR).trans hc

end PrintedActualChartFiniteState
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedActualChartFiniteState.samePick_preserves_frozenPlacements


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000

namespace PrintedActualChartFiniteState

variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {P : PairWindowSpec} {k : Rank a} {x : Bool→Diagram (printedDiagramSpec S)}
    {W : Bool→List (PrintedRawFiniteRead L S)} {A : Finset (PrintedRawPairSource (a:=a))}
    {B : TypedPairFinitePackets a} {hB : B.facts.Finite}
    {A₀ : Finset (PrintedRawPairSource (a:=a))}

variable (C E : PrintedActualChartFiniteState P S k x
    (fun _=>printedIdReindexing (printedDiagramSpec S)) W A)
  (hPick : E.pick=C.pick)
  (F : PrintedPacketAnchorFreeze S P k B hB A₀)
  (hCF : C.packet.Includes F.C) (hA : F.targetRoster⊆A)
  (hFacts : E.packet.facts=B.facts ∪ C.packet.motionReadFacts
    (printedRawRosterReads S P k (A.toList.map C.pickedSource)))
  (gap : PrintedWidthTwo (L:=L) a)

include C hPick F hCF hA hFacts gap

/-- Every initial trimmed first-class fact is physically witnessed by an
active selected target row. Old B facts use their frozen anchor. Newly
recorded facts use a row of the exact trim read list. The representative
may use either incident side of the physical class. -/
theorem firstClassOrigin_afterTrim
    (r : Rank a) (hr : r.1=k.1+1) (b : Bool) (u t : ℕ)
    (hFact : ((P.firstClassKey S k r hr b u).2.2,t)∈
      (E.packet.firstClasses (pairRawParentKey P S k r b u) (P.firstClassKey S k r hr b u).2.1).graph) :
    ∃ s v,(⟨s,r,v⟩ : PrintedRawPairSource (a:=a))∈A ∧
      P.firstClassKey S k r hr s v=
        P.firstClassKey S k r hr b ((E.packet.installedReindex P S k b).perm r u) := by
  let p := pairRawParentKey P S k r b u
  let K := (P.firstClassKey S k r hr b u).2.1
  let i := (P.firstClassKey S k r hr b u).2.2
  have h : (.firstClass p K,i,t)∈E.packet.facts := hFact
  by_cases hOld : (.firstClass p K,i,t)∈B.facts
  · obtain ⟨v,hV,hKey⟩ := F.oldFirstClass_targetRepresentative_of_placements gap E.packet
      (C.samePick_preserves_frozenPlacements E hPick F hCF hA) r hr b u t hOld
    exact ⟨b,v,hA hV,hKey⟩
  · obtain ⟨d,hd,hr',hSource,_⟩ := TypedPairFinitePackets.newFrozenFirstClass_has_actualRow
      S P k B C.packet E.packet (A.toList.map C.pickedSource) hFacts p K i t h hOld
    obtain ⟨⟨s,q,v⟩,hV,rfl⟩ := List.mem_map.mp hd
    change q.1=k.1+1 at hr'
    have hQR : q=r := Subtype.ext (hr'.trans hr.symm)
    subst q
    have hV' := Finset.mem_toList.mp hV
    have hKey : P.firstClassKey S k r hr s (C.pick s r v)=P.firstClassKey S k r hr b u := hSource
    have hMoved := (E.packet.firstKey_iff P S gap k r hr s b (C.pick s r v) u).mpr hKey
    have hPickV := E.placed s r v hV' E.packet (fun _=>Finset.Subset.refl _)
    change (E.packet.installedReindex P S k s).perm r (E.pick s r v)=v at hPickV
    rw [hPick] at hPickV
    rw [hPickV] at hMoved
    exact ⟨s,v,hV',hMoved⟩

/-- Extra classes are side-tagged. Every initial trimmed fact has a same-side
active target representative with the complete actual target key. -/
theorem extraClassOrigin_afterTrim
    (r : Rank a) (hr : r.1=k.1+2) (b : Bool) (hb : P.extra b=true) (u t : ℕ)
    (hFact : ((P.extraClassKey S k r hr b hb u).2,t)∈
      (E.packet.extraClasses b (pairRawParentKey P S k r b u)).graph) :
    ∃ v,(⟨b,r,v⟩ : PrintedRawPairSource (a:=a))∈A ∧
      P.extraClassKey S k r hr b hb v=
        P.extraClassKey S k r hr b hb ((E.packet.installedReindex P S k b).perm r u) := by
  let p := pairRawParentKey P S k r b u
  let i := (P.extraClassKey S k r hr b hb u).2
  have h : (.extraClass b p,i,t)∈E.packet.facts := hFact
  by_cases hOld : (.extraClass b p,i,t)∈B.facts
  · obtain ⟨v,hV,hKey⟩ := F.oldExtraClass_targetRepresentative_of_placements gap E.packet
      (C.samePick_preserves_frozenPlacements E hPick F hCF hA) r hr b hb u t hOld
    exact ⟨v,hA hV,hKey⟩
  · obtain ⟨d,hd,hr',hb',hSide,hSource,_⟩ := TypedPairFinitePackets.newFrozenExtraClass_has_actualRow
      S P k B C.packet E.packet (A.toList.map C.pickedSource) hFacts b p i t h hOld
    obtain ⟨⟨s,q,v⟩,hV,rfl⟩ := List.mem_map.mp hd
    change q.1=k.1+2 at hr'
    change s=b at hSide
    have hQR : q=r := Subtype.ext (hr'.trans hr.symm)
    subst q
    subst s
    have hV' := Finset.mem_toList.mp hV
    have hKey : P.extraClassKey S k r hr b hb (C.pick b r v)=P.extraClassKey S k r hr b hb u := hSource
    have hMoved := (E.packet.extraKey_iff P S gap k r hr b hb (C.pick b r v) u).mpr hKey
    have hPickV := E.placed b r v hV' E.packet (fun _=>Finset.Subset.refl _)
    change (E.packet.installedReindex P S k b).perm r (E.pick b r v)=v at hPickV
    rw [hPick] at hPickV
    rw [hPickV] at hMoved
    exact ⟨v,hV',hMoved⟩

end PrintedActualChartFiniteState
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedActualChartFiniteState.firstClassOrigin_afterTrim
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedActualChartFiniteState.extraClassOrigin_afterTrim


namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000

/-- Every class mapping initially present has a real representative in the
active target roster. Later class-only actions may instead use their own
explicit virtual memo. -/
structure PrintedRepresentedClassFacts {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (C : TypedPairFinitePackets a) (A : Finset (PrintedRawPairSource (a:=a))) : Prop where
  first : ∀ (r : Rank a) (hr : r.1=k.1+1) (b : Bool) (u t : ℕ),
    ((P.firstClassKey S k r hr b u).2.2,t)∈
      (C.firstClasses (pairRawParentKey P S k r b u) (P.firstClassKey S k r hr b u).2.1).graph →
    ∃ s v,(⟨s,r,v⟩ : PrintedRawPairSource)∈A ∧
      P.firstClassKey S k r hr s v=P.firstClassKey S k r hr b ((C.installedReindex P S k b).perm r u)
  extra : ∀ (r : Rank a) (hr : r.1=k.1+2) (b : Bool) (hb : P.extra b=true) (u t : ℕ),
    ((P.extraClassKey S k r hr b hb u).2,t)∈(C.extraClasses b (pairRawParentKey P S k r b u)).graph →
    ∃ v,(⟨b,r,v⟩ : PrintedRawPairSource)∈A ∧
      P.extraClassKey S k r hr b hb v=P.extraClassKey S k r hr b hb ((C.installedReindex P S k b).perm r u)

theorem printedPairedChronologicalBlueprint_exists_clean {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k : Rank a)
    (x : Bool→Diagram (printedDiagramSpec S)) (hz : P.PhysicalPairCompatible S k x)
    (hDistinct : P.PointOwnersDistinct S k x) (hc : Countable (Rank a)) (gap : PrintedWidthTwo (L:=L) a)
    (B : TypedPairFinitePackets a) (hB : B.facts.Finite) (U : Set (P.ExactPairChart S k)) (hU : IsOpen U)
    (hSections : ∀ A : Finset (PrintedRawPairSource (a:=a)),
      Dense ((fun q=>(P.selectedPayloadSplit S k A).symm
        (((P.selectedPayloadSplit S k A) (PrintedActualOldPathSeed.temporaryChart (B:=B) (z:=x))).1,q))
          ⁻¹' U)) :
    ∃ T : PrintedPairedChronologicalBlueprint S P k x B U,
      T.initial.Clean ∧ PrintedRepresentedClassFacts S P k T.initial.packet T.A := by
  obtain ⟨Z,hPrefixes⟩ := printedActualOldPathSeed_exists_with_prefixes S P k hc gap B hB x hDistinct
  obtain ⟨c,W,hBase,hPres,hW,hU',hFix⟩ := Z.exists_center hz U hU (hSections Z.frozen.targetRoster)
  obtain ⟨top,hTop⟩ := PrintedRawFiniteRead.pathDepth_finiteBound W
  obtain ⟨C,hCZ,hCf,hInstall⟩ := Z.installContinuations c hFix top
  let A := Z.frozen.targetRoster ∪ Z.targetTail c top
  obtain ⟨hO,hOne,hP⟩ := Z.activeTarget_closed c top hPrefixes hFix
  obtain ⟨E,R,l,hAR,hWE,hE,hBound,hCov,hBits,hPaths,hRO,hRS,hRP,hN,hMem,hOrder⟩ :=
    printedFiniteFullChronologicalRequest S P k c W hW A hO hOne hP
  have hEtop (b : Bool) (r : Rank a) (hr : IsSuccLimit r.1) (i j n v w : ℕ)
      (h : (.path r hr i j n v w : PrintedRawFiniteRead L S)∈E b) : n≤top :=
    hBound top hTop b _ h
  obtain ⟨I,hI⟩ := Z.seed_after_continuations hz c hBase hPres E hE C hCf hCZ top hEtop hInstall
  have hIC : I.packet.Includes Z.frozen.C := hI.symm ▸ hCZ
  have hIB : I.packet.Includes B := TypedPairFinitePackets.includes_trans Z.frozen.includes hIC
  have hOld (d : PrintedRawPairSource (a:=a)) (hd : d∈B.realRawAnchors S P k hB) :
      d.motionImage (I.packet.installedReindex P S k)∈A := by
    have hr : d∈B.rawAnchors S P k hB := B.realAnchors_sub_rawAnchors S P k hB hd
    have hf : d∈Z.frozen.roster := Z.frozen.contains (Finset.mem_union_right _ hr)
    have he := congrArg (fun j=>(⟨d.side,d.rank,j⟩ : PrintedRawPairSource))
      (Z.frozen.stable d hf I.packet hIC)
    rw [show d.motionImage (I.packet.installedReindex P S k)=d.motionImage (B.installedReindex P S k) from he]
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨d,hf,rfl⟩)
  obtain ⟨Q,hQB,hPick,hClean,hFacts⟩ := I.trimClean gap B hIB hB hOld hO hOne hP
  have old : ∀ b (r : Rank a) (hr : IsSuccLimit r.1) i j n v w,
      (.path r hr i j n v w : PrintedRawFiniteRead L S)∈E b →
        (⟨b,r,j⟩ : PrintedRawPairSource)∈A → (⟨b,(scheduleLadder L r hr n).1,w⟩ : PrintedRawPairSource)∈A := by
    intro b r hr i j n v w h hd
    have hR := Z.activeOld_targetRung_mem c top hPrefixes hFix ⟨b,r,j⟩ hd hr n (hEtop b r hr i j n v w h)
    have he := hE b _ h
    change PrintedRawFiniteRead.centeredRung (P.exactChartDiagram S k b c) r hr j n=w at he
    change (⟨b,(scheduleLadder L r hr n).1,
      PrintedRawFiniteRead.centeredRung (P.exactChartDiagram S k b c) r hr j n⟩
      : PrintedRawPairSource)∈A at hR
    simpa only [he] using hR
  let T : PrintedPairedChronologicalBlueprint S P k x B U :=
    ⟨c,E,A,R,l,Q,hQB,hAR,hE,hCov,hBits,hPaths,old,hRO,hRS,hRP,hO,hOne,hP,hN,hMem,hOrder,
      fun t ht=>hU' t (fun b q hq=>ht b q (hWE b q hq))⟩
  refine ⟨T,hClean,⟨?_,?_⟩⟩
  · intro r hr b u t ht
    exact I.firstClassOrigin_afterTrim Q hPick Z.frozen hIC Finset.subset_union_left hFacts gap r hr b u t ht
  · intro r hr b hb u t ht
    exact I.extraClassOrigin_afterTrim Q hPick Z.frozen hIC Finset.subset_union_left hFacts gap r hr b hb u t ht

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedPairedChronologicalBlueprint_exists_clean
