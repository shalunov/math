import IUPrintedCorpusAllSplitChartsStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000

theorem printedPhysicalFirstSort_owner_iff_sameParent {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (k r : Rank a)
    (hr : r.1=k.1+1) (hlt : k.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨k,hlt⟩ hr.symm p)
    (x y : Diagram (printedDiagramSpec S)) (gap : PrintedWidthTwo (L:=L) a)
    (N : RawReindexing (printedDiagramSpec S))
    (hDiff : printedPhysicalSplitPrivate (printedDiagramSpec S) x y k false=true ∨
      printedPhysicalSplitPrivate (printedDiagramSpec S) x y k true=true)
    (occurs : SplitClassKind→Prop) (hTwo : occurs .twoSided)
    (Local : ∀ par, PrintedPhysicalFirstLocal S hc E r k hr.symm hlt p h x y N par occurs) :
    let P : PairWindowSpec := ⟨printedPhysicalSplitPrivate (printedDiagramSpec S) x y k,hDiff,occurs,hTwo⟩
    ∀ R : ∀ b, PrintedChartLocalEnumeration S P k b,
      (∀ b q, q.1<k.1→R b q=printedLocalEnumeration_default S P k b q) →
      (∀ b par, R b r par =
        (Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_firstSuccessor k r hr b))).trans
          ((Local par).slots b)) →
      let F := printedCorpusSortPair S P k N R
      ∀ b c i j, (actualPairRankPosition S P k r b i).1=(actualPairRankPosition S P k r c j).1 →
        (P.firstClassKey S k r hr b i=P.firstClassKey S k r hr c j ↔ printedOriginalFirstKey S hc E r k hr.symm hlt p h x y b ((F b).perm r |>.symm i)=
          printedOriginalFirstKey S hc E r k hr.symm hlt p h x y c ((F c).perm r |>.symm j)) := by
  let D := printedDiagramSpec S
  let P : PairWindowSpec := ⟨printedPhysicalSplitPrivate D x y k,hDiff,occurs,hTwo⟩
  dsimp only
  intro R hDefault hLocal b c i j hPar
  let B := fun b=>printedSortFromLocalEnumeration S P k b (R b)
  let F := printedCorpusSortPair S P k N R
  have hFixed (b : Bool) (r : Rank a) (hr : r.1<k.1) : (B b).perm r=Equiv.refl _ :=
    printedSortFromLocalEnumeration_fixes_before S P k b (R b) (hDefault b) r hr
  have old (b : Bool) (i : ℕ) :
      printedUnnormalizeIndex N r b ((B b).perm r |>.symm i) = ((F b).perm r |>.symm i) := by
    cases b <;> rfl
  change P.firstClassKey S k r hr b i=P.firstClassKey S k r hr c j ↔ printedOriginalFirstKey S hc E r k hr.symm hlt p h x y b ((F b).perm r |>.symm i)=
    printedOriginalFirstKey S hc E r k hr.symm hlt p h x y c ((F c).perm r |>.symm j)
  rw [←old b i,←old c j]
  obtain ⟨i₀,rfl⟩ := ((B b).perm r).surjective i
  obtain ⟨j₀,rfl⟩ := ((B c).perm r).surjective j
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  have hp b (i : ℕ) :
      (actualPairRankPosition S P k r b ((B b).perm r i)).1=(scheduleNode S r).parentSlot i :=
    printedSort_preserves_local_window_parent S P k b (B b) (hFixed b) gap r
      (windowFirst_le_second k r hr) i
  have hp' : (scheduleNode S r).parentSlot i₀=(scheduleNode S r).parentSlot j₀ := by
    exact (hp b i₀).symm.trans (hPar.trans (hp c j₀))
  let par := (scheduleNode S r).parentSlot i₀
  let u := ((Local par).slots b).symm ⟨i₀,rfl⟩
  let v := ((Local par).slots c).symm ⟨j₀,hp'.symm⟩
  have oldDigit (b : Bool) (i₀ : ℕ) (pa : (scheduleNode S r).physicalParent)
      (ha : (scheduleNode S r).parentSlot i₀=pa) :
      P.classDigitRaw S k r hr b ((B b).perm r i₀)=((Local pa).slots b).symm ⟨i₀,ha⟩ := by
    subst pa
    unfold PairWindowSpec.classDigitRaw B
    rw [printedSortFromLocalEnumeration_reads S P k b _ r i₀,hLocal b]
    let cast : (P.childAt k r b).Digit ≃
        FirstSuccessorChildDigit occurs (fun e=> !(printedPhysicalSplitPrivate D x y k e)) b :=
      Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_firstSuccessor k r hr b))
    let crt := (Local ((scheduleNode S r).parentSlot i₀)).slots b
    change cast ((cast.trans crt).symm ⟨i₀,rfl⟩)=crt.symm ⟨i₀,rfl⟩
    exact cast.apply_symm_apply _
  have H : P.firstClassKey S k r hr b ((B b).perm r i₀)=P.firstClassKey S k r hr c ((B c).perm r j₀) ↔
      firstSuccessorClassOwner u=firstSuccessorClassOwner v := by
    have he : (scheduleNode S r).physicalParentCode (actualPairRankPosition S P k r b ((B b).perm r i₀)).1 =
        (scheduleNode S r).physicalParentCode (actualPairRankPosition S P k r c ((B c).perm r j₀)).1 :=
      congrArg (scheduleNode S r).physicalParentCode hPar
    change (_,firstSuccessorClassOwner (P.classDigitRaw S k r hr b ((B b).perm r i₀)))=
      (_,firstSuccessorClassOwner (P.classDigitRaw S k r hr c ((B c).perm r j₀))) ↔ _
    rw [Prod.mk.injEq,oldDigit b i₀ par rfl,oldDigit c j₀ par hp'.symm]
    exact and_iff_right he
  have E := (Local par).key_iff b c u v
  have hLeft : (Local par).slots b u=⟨i₀,rfl⟩ := ((Local par).slots b).apply_symm_apply _
  have hRight : (Local par).slots c v=⟨j₀,hp'.symm⟩ := ((Local par).slots c).apply_symm_apply _
  rw [hLeft,hRight] at E
  exact H.trans E.symm

theorem printedPhysicalExtraSort_owner_iff_sameParent {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (k r s : Rank a)
    (hr : r.1=k.1+2) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x : Diagram (printedDiagramSpec S)) (gap : PrintedWidthTwo (L:=L) a)
    (N : RawReindexing (printedDiagramSpec S)) (P : PairWindowSpec)
    (H : Set (PrintedAlphabetName (printedDiagramSpec S) s))
    (b : Bool) (hb : P.extra b=true)
    (Local : ∀ par, PrintedPhysicalExtraLocal S hc E r s hs hlt p h x H N b par)
    (R : ∀ c, PrintedChartLocalEnumeration S P k c)
    (hDefault : ∀ c q, q.1<k.1→R c q=printedLocalEnumeration_default S P k c q)
    (hLocal : ∀ par, R b r par=
      (Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_extra k r hr b hb))).trans ((Local par).slots)) :
    let F := printedCorpusSortPair S P k N R
    ∀ i j, (actualPairRankPosition S P k r b i).1=(actualPairRankPosition S P k r b j).1 →
      (P.extraClassKey S k r hr b hb i=P.extraClassKey S k r hr b hb j ↔ printedOneSideClassKey S hc E r s hs hlt p h x H ((F b).perm r |>.symm i)=
        printedOneSideClassKey S hc E r s hs hlt p h x H ((F b).perm r |>.symm j)) := by
  let D := printedDiagramSpec S
  let B := fun b=>printedSortFromLocalEnumeration S P k b (R b)
  let F := printedCorpusSortPair S P k N R
  dsimp only
  intro i j hPar
  have hFixed (r : Rank a) (hr : r.1<k.1) : (B b).perm r=Equiv.refl _ :=
    printedSortFromLocalEnumeration_fixes_before S P k b (R b) (hDefault b) r hr
  have old (i : ℕ) :
      printedUnnormalizeIndex N r b ((B b).perm r |>.symm i) = ((F b).perm r |>.symm i) := by
    cases b <;> rfl
  change P.extraClassKey S k r hr b hb i=P.extraClassKey S k r hr b hb j ↔ printedOneSideClassKey S hc E r s hs hlt p h x H ((F b).perm r |>.symm i)=
    printedOneSideClassKey S hc E r s hs hlt p h x H ((F b).perm r |>.symm j)
  rw [←old i,←old j]
  obtain ⟨i₀,rfl⟩ := ((B b).perm r).surjective i
  obtain ⟨j₀,rfl⟩ := ((B b).perm r).surjective j
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  have hp (i : ℕ) :
      (actualPairRankPosition S P k r b ((B b).perm r i)).1=(scheduleNode S r).parentSlot i :=
    printedSort_preserves_local_window_parent S P k b (B b) hFixed gap r hr.le i
  have hp' : (scheduleNode S r).parentSlot i₀=(scheduleNode S r).parentSlot j₀ := by
    exact (hp i₀).symm.trans (hPar.trans (hp j₀))
  let par := (scheduleNode S r).parentSlot i₀
  let u := (Local par).slots.symm ⟨i₀,rfl⟩
  let v := (Local par).slots.symm ⟨j₀,hp'.symm⟩
  have oldDigit (i₀ : ℕ) (pa : (scheduleNode S r).physicalParent)
      (ha : (scheduleNode S r).parentSlot i₀=pa) :
      P.extraDigitRaw S k r hr b hb ((B b).perm r i₀)=(Local pa).slots.symm ⟨i₀,ha⟩ := by
    subst pa
    unfold PairWindowSpec.extraDigitRaw B
    rw [printedSortFromLocalEnumeration_reads S P k b _ r i₀,hLocal]
    let cast : (P.childAt k r b).Digit ≃ ℕ×ℕ :=
      Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_extra k r hr b hb))
    let crt := (Local ((scheduleNode S r).parentSlot i₀)).slots
    change cast ((cast.trans crt).symm ⟨i₀,rfl⟩)=crt.symm ⟨i₀,rfl⟩
    exact cast.apply_symm_apply _
  have H : P.extraClassKey S k r hr b hb ((B b).perm r i₀)=P.extraClassKey S k r hr b hb ((B b).perm r j₀) ↔
      u.1=v.1 := by
    have he : (scheduleNode S r).physicalParentCode (actualPairRankPosition S P k r b ((B b).perm r i₀)).1 =
        (scheduleNode S r).physicalParentCode (actualPairRankPosition S P k r b ((B b).perm r j₀)).1 :=
      congrArg (scheduleNode S r).physicalParentCode hPar
    change (_,(P.extraDigitRaw S k r hr b hb ((B b).perm r i₀)).1)=
      (_,(P.extraDigitRaw S k r hr b hb ((B b).perm r j₀)).1) ↔ _
    rw [Prod.mk.injEq,oldDigit i₀ par rfl,oldDigit j₀ par hp'.symm]
    exact and_iff_right he
  have E := (Local par).key_iff u v
  have hLeft : (Local par).slots u=⟨i₀,rfl⟩ := ((Local par).slots).apply_symm_apply _
  have hRight : (Local par).slots v=⟨j₀,hp'.symm⟩ := ((Local par).slots).apply_symm_apply _
  rw [hLeft,hRight] at E
  exact H.trans E.symm

theorem printedPhysicalSplitSort_owners_iff_sameParent {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (gap : PrintedWidthTwo (L:=L) a)
    (k : Rank a) (x y : Diagram (printedDiagramSpec S))
    (N : RawReindexing (printedDiagramSpec S))
    (hDiff : printedPhysicalSplitPrivate (printedDiagramSpec S) x y k false=true ∨
      printedPhysicalSplitPrivate (printedDiagramSpec S) x y k true=true)
    (occurs : SplitClassKind→Prop) (hTwo : occurs .twoSided)
    (Local : ∀ par, PrintedPhysicalSplitLocal S hc tag E Q T k x y N par) :
    let D := printedDiagramSpec S
    let C := printedConcreteMasterCorpus S hc tag E Q T
    let P : PairWindowSpec := ⟨printedPhysicalSplitPrivate D x y k,hDiff,occurs,hTwo⟩
    let hChild (b : Bool) : P.childAt k k b=.split (P.privatePart b) := by simp [PairWindowSpec.childAt]
    ∀ R : ∀ b, PrintedChartLocalEnumeration S P k b,
      (∀ b r, r.1<k.1→R b r=printedLocalEnumeration_default S P k b r) →
      (∀ b p₀, R b k p₀ =
        (Equiv.cast (congrArg PairChildSpec.Digit (hChild b))).trans ((Local p₀).slots b)) →
      let F := printedCorpusSortPair S P k N R
      ∀ i j, (actualPairRankPosition S P k k false i).1=(actualPairRankPosition S P k k true j).1 →
        (P.vertexOwner S k k false i=P.vertexOwner S k k true j ↔
          vertexEq D (C x) (C y) k ((F false).perm k |>.symm i) ((F true).perm k |>.symm j)) := by
  let D := printedDiagramSpec S
  let C := printedConcreteMasterCorpus S hc tag E Q T
  let P : PairWindowSpec := ⟨printedPhysicalSplitPrivate D x y k,hDiff,occurs,hTwo⟩
  let hChild (b : Bool) : P.childAt k k b=.split (P.privatePart b) := by simp [PairWindowSpec.childAt]
  dsimp only
  intro R hDefault hRLocal
  let B (b : Bool) := printedSortFromLocalEnumeration S P k b (R b)
  have hFixed (b : Bool) (r : Rank a) (hr : r.1<k.1) : (B b).perm r=Equiv.refl _ := by
    refine printedSortFromLocalEnumeration_fixes_before S P k b (R b) ?_ r hr
    exact hDefault b
  let F := printedCorpusSortPair S P k N R
  intro i j hp
  obtain ⟨u,rfl⟩ := ((F false).perm k).surjective i
  obtain ⟨v,rfl⟩ := ((F true).perm k).surjective j
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  let w := N.perm k v
  have hLeft := printedSort_preserves_local_window_parent S P k false (B false) (hFixed false) gap k
    (by exact le_add_right (le_refl _)) u
  have hRight := printedSort_preserves_local_window_parent S P k true (B true) (hFixed true) gap k
    (by exact le_add_right (le_refl _)) w
  have hPar : (scheduleNode S k).parentSlot u=(scheduleNode S k).parentSlot w :=
    hLeft.symm.trans (hp.trans hRight)
  let par := (scheduleNode S k).parentSlot u
  let d := (Local par).slots false |>.symm ⟨u,rfl⟩
  let e := (Local par).slots true |>.symm ⟨w,hPar.symm⟩
  have oldDigit (b : Bool) (i : ℕ) (pa : (scheduleNode S k).physicalParent)
      (ha : (scheduleNode S k).parentSlot i=pa) :
      P.splitDigitRaw S k b ((B b).perm k i)=((Local pa).slots b).symm ⟨i,ha⟩ := by
    subst pa
    unfold PairWindowSpec.splitDigitRaw B
    rw [printedSortFromLocalEnumeration_reads S P k b _ k i,hRLocal b]
    let cast : (P.childAt k k b).Digit ≃
        SplitChildDigit (printedPhysicalSplitPrivate D x y k b) :=
      Equiv.cast (congrArg PairChildSpec.Digit (hChild b))
    let crt := (Local ((scheduleNode S k).parentSlot i)).slots b
    change cast ((cast.trans crt).symm ⟨i,rfl⟩)=crt.symm ⟨i,rfl⟩
    exact cast.apply_symm_apply _
  have hl : P.splitDigitRaw S k false ((F false).perm k u)=d := oldDigit false u par rfl
  have hr : P.splitDigitRaw S k true ((F true).perm k v)=e := oldDigit true w par hPar.symm
  rw [P.vertexOwner_atSplit_cross S k,hl,hr,and_iff_right hp]
  have H := (Local par).key_iff d e
  have hLeft : (Local par).slots false d=⟨u,rfl⟩ := ((Local par).slots false).apply_symm_apply _
  have hRight : (Local par).slots true e=⟨w,hPar.symm⟩ := ((Local par).slots true).apply_symm_apply _
  rw [hLeft,hRight] at H
  change vertexEq D (C x) (C y) k u ((N.perm k).symm (N.perm k v)) ↔ _ at H
  rw [Equiv.symm_apply_apply] at H
  exact H.symm

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedPhysicalFirstSort_owner_iff_sameParent
#print axioms InvariantsUniversality.Chapter4.Interval.printedPhysicalExtraSort_owner_iff_sameParent
#print axioms InvariantsUniversality.Chapter4.Interval.printedPhysicalSplitSort_owners_iff_sameParent
