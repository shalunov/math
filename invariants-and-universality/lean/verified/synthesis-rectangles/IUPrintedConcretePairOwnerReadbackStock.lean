import IUPrintedCorpusLocalOwnerIffsStock
import IUPrintedPairedOldReconstructionStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 4700000

/-- The physical normalization retains its exact semantic owner
readback. The same witness is used for table donation and the old
payload/path seed; a merely compatible chart does not suffice. -/
structure PrintedConcretePairReadback {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (k : Rank a) (x y : Diagram (printedDiagramSpec S)) (P : PairWindowSpec)
    (F : Bool→RawReindexing (printedDiagramSpec S)) : Prop where
  privateExact : P.privatePart=printedPhysicalSplitPrivate (printedDiagramSpec S) x y k
  compatible : let C := printedConcreteMasterCorpus S hc tag E Q T
    P.PhysicalPairCompatible S k (fun b=>(F b).map (if b then C y else C x))
  points : let C := printedConcreteMasterCorpus S hc tag E Q T
    P.PointOwnersDistinct S k (fun b=>(F b).map (if b then C y else C x))
  prior : let C := printedConcreteMasterCorpus S hc tag E Q T
    ∃ M : PrefixMatching (printedDiagramSpec S) k.1 (C x) (C y),
      ∀ r (hr : r.1<k.1) i,(F false).perm r i=(F true).perm r (M.perm r hr i)
  splitOwner : let D := printedDiagramSpec S
    let C := printedConcreteMasterCorpus S hc tag E Q T
    ∀ i j, (actualPairRankPosition S P k k false i).1=(actualPairRankPosition S P k k true j).1 →
      (P.vertexOwner S k k false i=P.vertexOwner S k k true j ↔
        vertexEq D (C x) (C y) k ((F false).perm k |>.symm i) ((F true).perm k |>.symm j))
  firstOwner : let D := printedDiagramSpec S
    ∀ r (hr : r.1=k.1+1), ∃ (p : Option (ParentSpec r)) (hlt : k.1<r.1)
      (h : D.shape r=.successor ⟨k,hlt⟩ hr.symm p),
      ∀ b c i j, (actualPairRankPosition S P k r b i).1=(actualPairRankPosition S P k r c j).1 →
        (P.firstClassKey S k r hr b i=P.firstClassKey S k r hr c j ↔
          printedOriginalFirstKey S hc E r k hr.symm hlt p h x y b ((F b).perm r |>.symm i)=
          printedOriginalFirstKey S hc E r k hr.symm hlt p h x y c ((F c).perm r |>.symm j))
  extraOwner : let D := printedDiagramSpec S
    ∀ r (hr : r.1=k.1+2) b (hb : P.extra b=true),
      ∃ (s : Rank a) (hs : s.1=k.1+1) (hlt : k.1<s.1) (p : Option (ParentSpec s))
        (h : D.shape s=.successor ⟨k,hlt⟩ hs.symm p)
        (hts : s.1+1=r.1) (htl : s.1<r.1) (p' : Option (ParentSpec r))
        (h' : D.shape r=.successor ⟨s,htl⟩ hts p'),
        ∀ i j, (actualPairRankPosition S P k r b i).1=(actualPairRankPosition S P k r b j).1 →
          (P.extraClassKey S k r hr b hb i=P.extraClassKey S k r hr b hb j ↔
            printedOneSideClassKey S hc E r s hts htl p' h' (if b then y else x)
              (printedSideNextShared D s k hs.symm hlt p h x y b) ((F b).perm r |>.symm i)=
            printedOneSideClassKey S hc E r s hts htl p' h' (if b then y else x)
              (printedSideNextShared D s k hs.symm hlt p h x y b) ((F b).perm r |>.symm j))

theorem printedConcreteCorpus_pair_readback_at_terminal_split {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (hT : ∀ r l (u v : PrintedRestrictionCode),u≠v→∃ n,T r (n::l) u≠T r (n::l) v)
    (gap : PrintedWidthTwo (L:=L) a)
    (k : Rank a) (hTop : ∀ r : Rank a,r.1≤k.1)
    (x y : Diagram (printedDiagramSpec S))
    (hP : Prefix (printedDiagramSpec S) k.1 x y) (hDiff : ¬rosterEq (printedDiagramSpec S) x y k) :
    let D := printedDiagramSpec S
    ∃ P : PairWindowSpec, ∃ F : Bool→RawReindexing D,
      PrintedConcretePairReadback S hc tag E Q T k x y P F := by
  let D := printedDiagramSpec S
  let C := printedConcreteMasterCorpus S hc tag E Q T
  obtain ⟨M,N,hPre,hN⟩ :=
    printedConcreteMasterCorpus_normalize_prior_indexwise S hc tag E Q T hT x y k hP
  let P : PairWindowSpec := ⟨printedPhysicalSplitPrivate D x y k,
    printedPhysicalSplitPrivate_nonempty D L hc x y k hP hDiff,
    (·=.twoSided),rfl⟩
  let Local := printedPhysicalSplitLocal_exact S hc tag E Q T hT k x y hP M N hN
  have hChild (b : Bool) : P.childAt k k b=.split (P.privatePart b) := by simp [PairWindowSpec.childAt]
  let R (b : Bool) : PrintedChartLocalEnumeration S P k b :=
    fun r par=>if e : r=k then by
      subst r
      exact (Equiv.cast (congrArg PairChildSpec.Digit (hChild b))).trans ((Local par).slots b)
    else printedLocalEnumeration_default S P k b r par
  let B (b : Bool) := printedSortFromLocalEnumeration S P k b (R b)
  have hFixed (b : Bool) (r : Rank a) (hr : r.1<k.1) : (B b).perm r=Equiv.refl _ := by
    refine printedSortFromLocalEnumeration_fixes_before S P k b (R b) ?_ r hr
    intro q hq
    funext p
    simp [R,show q≠k from fun he=> (ne_of_lt hq) (congrArg Subtype.val he)]
  let F : Bool→RawReindexing D
    | false => B false
    | true => N.after (B true)
  let z := fun b=>(F b).map (if b then C y else C x)
  have hTogether (q : Rank a) (hq : q.1<k.1) (i : ℕ) :
      (F false).perm q i=(F true).perm q (M.perm q hq i) :=
    RawReindexing.after_prefix_alignment M N (B false) (B true) hN
      (fun q hq i=>by rw [hFixed false q hq]; rfl)
      (fun q hq i=>by rw [hFixed true q hq]; rfl) q hq i
  have row (r : Rank a) (i j : ℕ)
      (hEq : P.vertexOwner S k r false i=P.vertexOwner S k r true j) : z false r i=z true r j := by
    obtain ⟨u,rfl⟩ := ((F false).perm r).surjective i
    obtain ⟨v,rfl⟩ := ((F true).perm r).surjective j
    apply matchedRawSlots_same_entry_after_sorted_prefix L hc (C x) (C y) k r (hTop r) M
      (F false) (F true) hTogether u v
    by_cases hr : r.1<k.1
    · have hIdx : (F false).perm r u=(F true).perm r v :=
        PrintedVertexOwner.prefix.inj (by simpa [PairWindowSpec.vertexOwner,hr] using hEq)
      exact (M.matchesValue r hr u v).mpr (((F true).perm r).injective (hIdx.symm.trans (hTogether r hr u)))
    · have hR : r=k := Subtype.ext (le_antisymm (hTop r) (le_of_not_gt hr))
      subst r
      obtain ⟨hp,hd⟩ := (P.vertexOwner_atSplit_cross S k _ _).mp hEq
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
      have hRLocal (b : Bool) (p₀ : (scheduleNode S k).physicalParent) :
          R b k p₀ = (Equiv.cast (congrArg PairChildSpec.Digit (hChild b))).trans ((Local p₀).slots b) := by
        simp [R]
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
      rw [hl,hr] at hd
      have truth := ((Local par).key_iff d e).mpr hd
      change vertexEq D (C x) (C y) k _ ((N.perm k).symm _) at truth
      simpa [d,e,w] using truth
  have hRLocal (b : Bool) (p₀ : (scheduleNode S k).physicalParent) :
      R b k p₀ = (Equiv.cast (congrArg PairChildSpec.Digit (hChild b))).trans ((Local p₀).slots b) := by
    simp [R]
  have hSame (r : Rank a) (hr : r.1<k.1) : z false r=z true r := by
    funext i
    exact row r i i (by simp [PairWindowSpec.vertexOwner,hr])
  have hGeneric (b : Bool) : z b ∈ printedGenericDiagrams D := by
    cases b with
    | false =>
      exact (F false).preserves_printedGenericDiagrams _ (printedConcreteMasterCorpus_mem_generic S hc tag E Q T hT x)
    | true =>
      exact (F true).preserves_printedGenericDiagrams _ (printedConcreteMasterCorpus_mem_generic S hc tag E Q T hT y)
  have hPoint := P.pointOwnersDistinct_of_aligned_split S k z hGeneric hSame
    (printedPhysicalSplitSort_point_owner S hc tag E Q T k x y N P.distinct P.occurs P.twoSided Local R hRLocal hSame)
  have hComp : P.PhysicalPairCompatible S k z := by
    apply P.physicalPairCompatible_of_sorted_aliases S k z
    · intro r b c i j he
      cases b <;> cases c
      · obtain rfl := P.vertexOwner_injectiveOnSide S k r false he
        rfl
      · exact row r i j he
      · exact (row r j i he.symm).symm
      · obtain rfl := P.vertexOwner_injectiveOnSide S k r true he
        rfl
    · intro r hr
      exact False.elim ((not_lt_of_ge (hTop r)) (hr.symm ▸ lt_add_one k.1))
    · intro r q hr hq heq
      exact False.elim ((not_lt_of_ge (hTop q)) (hq.symm ▸ lt_add_one k.1))
  refine ⟨P,F,⟨rfl,hComp,hPoint,⟨M,hTogether⟩,?_,?_,?_⟩⟩
  · exact printedPhysicalSplitSort_owners_iff_sameParent S hc tag E Q T gap k x y N
      P.distinct P.occurs P.twoSided Local R (fun b q hq=>by
        funext p
        change R b q p=printedLocalEnumeration_default S P k b q p
        simp [R,show q≠k from fun he=>ne_of_lt hq (congrArg Subtype.val he)]) hRLocal
  · dsimp only
    intro r hr
    exact False.elim ((not_lt_of_ge (hTop r)) (hr.symm ▸ lt_add_one k.1))
  · dsimp only
    intro r hr
    have he : k.1<r.1 := by rw [hr,←one_add_one_eq_two,←add_assoc]; exact (lt_add_one _).trans (lt_add_one _)
    exact False.elim ((not_lt_of_ge (hTop r)) he)

set_option maxHeartbeats 4500000 in
theorem printedConcreteCorpus_pair_readback_with_successor {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (hT : ∀ r l (u v : PrintedRestrictionCode),u≠v→∃ n,T r (n::l) u≠T r (n::l) v)
    (gap : PrintedWidthTwo (L:=L) a)
    (k t : Rank a) (ht : t.1=k.1+1)
    (x y : Diagram (printedDiagramSpec S))
    (hP : Prefix (printedDiagramSpec S) k.1 x y) (hDiff : ¬rosterEq (printedDiagramSpec S) x y k) :
    let D := printedDiagramSpec S
    ∃ P : PairWindowSpec, ∃ F : Bool→RawReindexing D,
      PrintedConcretePairReadback S hc tag E Q T k x y P F := by
  let D := printedDiagramSpec S
  let C := printedConcreteMasterCorpus S hc tag E Q T
  obtain ⟨M,N,hPre,hN⟩ :=
    printedConcreteMasterCorpus_normalize_prior_indexwise S hc tag E Q T hT x y k hP
  obtain ⟨p,hlt,h⟩ := shape_at_successor ht.symm (D.shape t)
  have hParentEarlier (q : ParentSpec t) (hq : p=some q) : q.rank.1.1<k.1 := by
    have hp : parentSpec (D.shape t)=some q := by rw [h,hq]; rfl
    rw [(printedDiagramAddressData S).nodeParent t] at hp
    exact printedParent_below_window S gap k t (windowFirst_le_second k t ht) q hp
  obtain ⟨q₀,hRef⟩ := printedFirstClass_reference_parent_pair S hc tag E Q T hT t k ht.symm hlt p h x y hP hParentEarlier M
  let occurs := PrintedClassesOccur (printedPhysicalClassKey S hc E t k ht.symm hlt p h x y 0 q₀)
  have hTwo : occurs .twoSided := printedPhysicalClassKind_twoSided S hc E t k ht.symm hlt p h x y 0 q₀ hRef
  have hDistinct := printedPhysicalSplitPrivate_nonempty D L hc x y k hP hDiff
  let P : PairWindowSpec := ⟨printedPhysicalSplitPrivate D x y k,hDistinct,occurs,hTwo⟩
  let Split := printedPhysicalSplitLocal_exact S hc tag E Q T hT k x y hP M N hN
  let First (par : (scheduleNode S t).physicalParent) :=
    printedPhysicalFirstLocal_exact S hc tag E Q T hT t k ht.symm hlt p h x y hP hParentEarlier M N hN par 0 q₀ hRef
  have hChild (b : Bool) : P.childAt k k b=.split (P.privatePart b) := by simp [PairWindowSpec.childAt]
  have hNext (r : Rank a) (hr : r.1=k.1+2) : t.1+1=r.1 := by
    rw [ht,hr,add_assoc,one_add_one_eq_two]
  let shape (r : Rank a) (hr : r.1=k.1+2) := shape_at_successor (hNext r hr) (D.shape r)
  let NextParent (r : Rank a) (hr : r.1=k.1+2) := (shape r hr).choose
  let NextLt (r : Rank a) (hr : r.1=k.1+2) := (shape r hr).choose_spec.choose
  let NextShape (r : Rank a) (hr : r.1=k.1+2) := (shape r hr).choose_spec.choose_spec
  let Extra (r : Rank a) (hr : r.1=k.1+2) (b : Bool) (hb : P.extra b=true)
      (par : (scheduleNode S r).physicalParent) :=
    printedPhysicalExtraLocal_from_palette S hc tag E Q T gap k t r ht hr hlt (NextLt r hr) (hNext r hr)
      p (NextParent r hr) h (NextShape r hr) x y 0 q₀ hRef P rfl rfl M N hN b hb par
  let R (b : Bool) : PrintedChartLocalEnumeration S P k b := fun r par=>
    if e : r=k then by
      subst r
      exact (Equiv.cast (congrArg PairChildSpec.Digit (hChild b))).trans ((Split par).slots b)
    else if e : r=t then by
      subst r
      exact (Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_firstSuccessor k t ht b))).trans ((First par).slots b)
    else if e : r.1=k.1+2 ∧ P.extra b=true then
      (Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_extra k r e.1 b e.2))).trans
        ((Extra r e.1 b e.2 par).slots)
    else printedLocalEnumeration_default S P k b r par
  have hRt : k.1<t.1 := by rw [ht]; exact lt_add_one _
  have hTK : t≠k := fun he=>ne_of_gt hRt (congrArg Subtype.val he)
  have hDefault (b : Bool) (r : Rank a) (hr : r.1<k.1) : R b r=printedLocalEnumeration_default S P k b r := by
    funext par
    have hNo : r.1≠k.1+2 := ne_of_lt (hr.trans (by
      have ht' : t.1<k.1+2 := by rw [ht,←one_add_one_eq_two,←add_assoc]; exact lt_add_one _
      exact hRt.trans ht'))
    simp [R,show r≠k from fun he=>ne_of_lt hr (congrArg Subtype.val he),
      show r≠t from fun he=>ne_of_lt (hr.trans hRt) (congrArg Subtype.val he),hNo]
  have hSplit (b : Bool) (par : (scheduleNode S k).physicalParent) :
      R b k par=(Equiv.cast (congrArg PairChildSpec.Digit (hChild b))).trans ((Split par).slots b) := by
    simp [R]
  have hFirst (b : Bool) (par : (scheduleNode S t).physicalParent) :
      R b t par=(Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_firstSuccessor k t ht b))).trans ((First par).slots b) := by
    simp [R,hTK]
  have hExtra (r : Rank a) (hr : r.1=k.1+2) (b : Bool) (hb : P.extra b=true)
      (par : (scheduleNode S r).physicalParent) :
      R b r par=(Equiv.cast (congrArg PairChildSpec.Digit (P.childAt_extra k r hr b hb))).trans
        ((Extra r hr b hb par).slots) := by
    have hp : t.1<r.1 := by rw [←hNext r hr]; exact lt_add_one _
    have hrk : r≠k := fun he=>ne_of_gt (hRt.trans hp) (congrArg Subtype.val he)
    have hrt : r≠t := fun he=>ne_of_gt hp (congrArg Subtype.val he)
    simp [R,hrk,hrt,hr,hb]
  let F := printedCorpusSortPair S P k N R
  let z := fun (b : Bool)=>(F b).map (if b then C y else C x)
  obtain ⟨hRows,hSemantic⟩ := printedPhysicalSplitSort_rows_and_values S hc tag E Q T gap k x y M N hN
    hDistinct occurs hTwo Split R hDefault hSplit
  have hKey := printedPhysicalFirstSort_owner_values S hc E k t ht hlt p h x y gap N hDistinct occurs hTwo
    First R hDefault hFirst
  have hCross (u v : ℕ) (hL : P.vertexOwner S k k false u=P.vertexOwner S k k true v) :
      vertexEq D (C x) (C y) k ((F false).perm k |>.symm u) ((F true).perm k |>.symm v) := by
    apply hSemantic
    rwa [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  have hSame (r : Rank a) (hr : r.1<k.1) : z false r=z true r := by
    funext i
    exact hRows r false true i i (by simp [PairWindowSpec.vertexOwner,hr])
  have hGeneric (b : Bool) : z b ∈ printedGenericDiagrams D := by
    cases b with
    | false =>
      exact (F false).preserves_printedGenericDiagrams _ (printedConcreteMasterCorpus_mem_generic S hc tag E Q T hT x)
    | true =>
      exact (F true).preserves_printedGenericDiagrams _ (printedConcreteMasterCorpus_mem_generic S hc tag E Q T hT y)
  have hPoint := P.pointOwnersDistinct_of_aligned_split S k z hGeneric hSame
    (printedPhysicalSplitSort_point_owner S hc tag E Q T k x y N hDistinct occurs hTwo Split R hSplit hSame)
  have hComp : P.PhysicalPairCompatible S k z := by
    apply P.physicalPairCompatible_of_sorted_aliases S k z hRows
    · intro r hr b c i j u v hu hv hC hL
      have he : r=t := Subtype.ext (hr.trans ht.symm)
      subst r
      exact printedSortedFirstClassAlias S hc tag E Q T hT P k t ht hlt p h x y hP F hCross hKey b c i j u v hu hv hC hL
    · intro r q hr hq heq b i j u v hb hTwoU hTwoV hC hL
      have hqt : q=t := Subtype.ext (hq.trans ht.symm)
      subst q
      have hK := printedPhysicalExtraSort_owner_values S hc E k r t hr (hNext r hr) (NextLt r hr)
        (NextParent r hr) (NextShape r hr) (if b then y else x) gap N P
        (printedSideNextShared D t k ht.symm hlt p h x y b) b hb (Extra r hr b hb) R hDefault (hExtra r hr b hb)
      exact printedSortedExtraClassAlias S hc tag E Q T P k t r ht hr hlt (NextLt r hr) (hNext r hr)
        p (NextParent r hr) h (NextShape r hr) x y rfl F hKey b i j u v hb hTwoU hL (hK i j) hC
  have hTogether (q : Rank a) (hq : q.1<k.1) (i : ℕ) :
      (F false).perm q i=(F true).perm q (M.perm q hq i) := by
    let B := fun b=>printedSortFromLocalEnumeration S P k b (R b)
    exact RawReindexing.after_prefix_alignment M N (B false) (B true) hN
      (fun q hq i=>by rw [printedSortFromLocalEnumeration_fixes_before S P k false
        (R false) (hDefault false) q hq]; rfl)
      (fun q hq i=>by rw [printedSortFromLocalEnumeration_fixes_before S P k true
        (R true) (hDefault true) q hq]; rfl) q hq i
  refine ⟨P,F,⟨rfl,hComp,hPoint,⟨M,hTogether⟩,?_,?_,?_⟩⟩
  · exact printedPhysicalSplitSort_owners_iff_sameParent S hc tag E Q T gap k x y N
      hDistinct occurs hTwo Split R hDefault hSplit
  · dsimp only
    intro r hr
    have he : r=t := Subtype.ext (hr.trans ht.symm)
    subst r
    exact ⟨p,hlt,h,printedPhysicalFirstSort_owner_iff_sameParent S hc E k t ht hlt p h x y gap N
      hDistinct occurs hTwo First R hDefault hFirst⟩
  · dsimp only
    intro r hr b hb
    exact ⟨t,ht,hlt,p,h,hNext r hr,NextLt r hr,NextParent r hr,NextShape r hr,
      printedPhysicalExtraSort_owner_iff_sameParent S hc E k r t hr (hNext r hr) (NextLt r hr)
        (NextParent r hr) (NextShape r hr) (if b then y else x) gap N P
        (printedSideNextShared D t k ht.symm hlt p h x y b) b hb (Extra r hr b hb) R hDefault (hExtra r hr b hb)⟩

theorem printedConcreteCorpus_pair_readback_at_any_split {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (hT : ∀ r l (u v : PrintedRestrictionCode),u≠v→∃ n,T r (n::l) u≠T r (n::l) v)
    (gap : PrintedWidthTwo (L:=L) a) (k : Rank a)
    (x y : Diagram (printedDiagramSpec S))
    (hP : Prefix (printedDiagramSpec S) k.1 x y) (hDiff : ¬rosterEq (printedDiagramSpec S) x y k) :
    let D := printedDiagramSpec S
    ∃ P : PairWindowSpec, ∃ F : Bool→RawReindexing D,
      PrintedConcretePairReadback S hc tag E Q T k x y P F := by
  by_cases hNext : k.1+1<a
  · exact printedConcreteCorpus_pair_readback_with_successor S hc tag E Q T hT gap k
      ⟨k.1+1,hNext⟩ rfl x y hP hDiff
  · have hTop (r : Rank a) : r.1≤k.1 := by
      by_contra hh
      have hr := lt_of_not_ge hh
      have hLe : k.1+1≤r.1 := by rw [←Order.succ_eq_add_one]; exact Order.succ_le_of_lt hr
      exact hNext (hLe.trans_lt r.2)
    exact printedConcreteCorpus_pair_readback_at_terminal_split S hc tag E Q T hT gap k hTop x y hP hDiff

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedConcreteCorpus_pair_readback_at_any_split
