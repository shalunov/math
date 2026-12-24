import IUPrintedConcreteFirstClassWithUpperStock
import IUPrintedConcreteTerminalFirstClassStock
import IUPrintedPairedNewClassExactStock
import IUPrintedActualMasterOrdinaryScoreFamilyStock

universe u v
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace PrintedConcretePairReadback
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
  {P : PairWindowSpec} {k : Rank a}

theorem firstClassSlot_kind
    (r : Rank a) (hr : r.1=k.1+1) (b : Bool) (w : (scheduleNode S r).physicalParent)
    (K : ActiveClassKind P.occurs b) (n : ℕ) :
    (P.classDigitRaw S k r hr b (printedRawFirstClassSlot S P k r hr b w K n)).1.1=K.1 :=
  congrArg (fun p : PrintedFirstClassKey=>p.2.1) (printedRawFirstClassSlot_class S P k r hr b w K n)

theorem firstClassSlot_on_singleton
    (r : Rank a) (hr : r.1=k.1+1) (b : Bool) (w : (scheduleNode S r).physicalParent)
    (K : ActiveClassKind P.occurs b) (n i : ℕ) (hSingle : (!(P.privatePart b))=true)
    (H : P.firstClassKey S k r hr b i=((scheduleNode S r).physicalParentCode w,K.1,n)) :
    printedRawFirstClassSlot S P k r hr b w K n=i := by
  let E := actualPairRankPosition S P k r b
  let D := printedChildAtFirst P k r b hr
  rcases hM : P.classDigitRaw S k r hr b i with ⟨K',n',m⟩
  have hw : (E i).1=w := (scheduleNode S r).physicalParentCode.injective (congrArg Prod.fst H)
  have Hs : (K'.1,n')=(K.1,n) := by
    have G := congrArg Prod.snd H
    change firstSuccessorClassOwner (P.classDigitRaw S k r hr b i)=(K.1,n) at G
    rwa [hM] at G
  have hk : K'=K := Subtype.ext (congrArg Prod.fst Hs)
  have hn : n'=n := congrArg Prod.snd Hs
  subst K'
  subst n'
  let := printedMemberOnSide_singleton K.1 (fun s=> !(P.privatePart s)) b K.2.2 hSingle
  have hm : printedFirstRepresentative P b K=m := Subsingleton.elim _ _
  change E.symm (w,D.symm ⟨K,n,printedFirstRepresentative P b K⟩)=i
  apply E.injective
  rw [Equiv.apply_symm_apply,hm,←hw]
  exact Prod.ext rfl (D.symm_apply_eq.mpr hM.symm)

theorem firstClass_lower_owner
    (r : Rank a) (hr : r.1=k.1+1) (b : Bool) {i j u : ℕ}
    (H : P.firstClassKey S k r hr b i=P.firstClassKey S k r hr b j)
    (hCommon : P.splitCommonRaw S k b u) :
    (⟨b,k,r,hr.symm,i,u⟩ : PrintedChartBitPort a).owner S P k=
      (⟨b,k,r,hr.symm,j,u⟩ : PrintedChartBitPort a).owner S P k := by
  change (P.occurrenceOwner S k (.bit b k r hr.symm i u))=
    (P.occurrenceOwner S k (.bit b k r hr.symm j u))
  simp only [PairWindowSpec.occurrenceOwner,printedPairEdgeMode,hr,dite_true,
    PairWindowSpec.bitOwner,hCommon,ite_true,H]

theorem firstClass_upper_owner
    (r t : Rank a) (hr : r.1=k.1+1) (ht : t.1=k.1+2) (hs : r.1+1=t.1)
    (b : Bool) (i u v : ℕ)
    (keyEq : printedFirstClassUpperPhysicalKey S P k t ht b
        (P.classDigitRaw S k r hr b i).1.1 u=
      printedFirstClassUpperPhysicalKey S P k t ht b
        (P.classDigitRaw S k r hr b i).1.1 v) :
    (⟨b,r,t,hs,u,i⟩ : PrintedChartBitPort a).owner S P k=
      (⟨b,r,t,hs,v,i⟩ : PrintedChartBitPort a).owner S P k := by
  change (P.occurrenceOwner S k (.bit b r t hs u i))=
    (P.occurrenceOwner S k (.bit b r t hs v i))
  by_cases A : P.extra b=true ∧ (P.classDigitRaw S k r hr b i).1.1=.twoSided
  · have G := Sum.inr.inj ((by simpa only [printedFirstClassUpperPhysicalKey,dite_eq_left A] using keyEq) :
      (Sum.inr (P.extraClassKey S k t ht b A.1 u) : ℕ⊕PrintedExtraClassKey)=
        Sum.inr (P.extraClassKey S k t ht b A.1 v))
    have htne : t.1≠k.1+1 := (show k.1+1<t.1 by rw [ht,←one_add_one_eq_two,←add_assoc]; exact lt_add_one _).ne'
    simp only [PairWindowSpec.occurrenceOwner,printedPairEdgeMode,dite_eq_right htne,
      dite_eq_left ht,PairWindowSpec.bitOwner,dite_eq_left A,G]
  · have e : u=v := Sum.inl.inj
      ((by simpa only [printedFirstClassUpperPhysicalKey,dite_eq_right A] using keyEq) :
        (Sum.inl u : ℕ⊕PrintedExtraClassKey)=Sum.inl v)
    rw [e]


theorem finiteFirst_trial_packet {J : Type v} [Fintype J] {D : Type*}
    (pick : J→ℕ) (K : ℕ→D) (bits : J→Bool)
    (hBits : ∀ j l,K (pick j)=K (pick l)→bits j=bits l) :
    ∃ B : List (ℕ×Bool), (B.map (fun e=>K e.1)).Nodup ∧
      (∀ e∈B,∃ j, e=(pick j,bits j)) ∧
      ∀ j,∃ e∈B,K e.1=K (pick j) ∧ e.2=bits j := by
  let X := (Finset.univ : Finset J).image (K ∘ pick)
  have repr (x : X) : ∃ j,K (pick j)=x.1 := by
    obtain ⟨j,_,h⟩ := Finset.mem_image.mp x.2
    exact ⟨j,h⟩
  let F (x : X) := (pick (repr x).choose,bits (repr x).choose)
  let B := (Finset.univ : Finset X).toList.map F
  refine ⟨B,?_,?_,?_⟩
  · rw [List.map_map]
    apply (Finset.nodup_toList _).map
    intro i j h
    apply Subtype.ext
    exact (repr i).choose_spec.symm.trans (h.trans (repr j).choose_spec)
  · intro e he
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp he
    exact ⟨(repr x).choose,rfl⟩
  · intro j
    let x : X := ⟨K (pick j),Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
    exact ⟨F x,List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ x)),
      (repr x).choose_spec,hBits _ _ (repr x).choose_spec⟩

theorem concreteFirstClassRole
    {hc : Countable (Rank a)} {tag : Rank a↪ℕ}
    {E : PrintedAlphabetEnumerators (printedDiagramSpec S)} {Q : PrintedBottomWordCode}
    {x y : Diagram (printedDiagramSpec S)} {F : Bool→RawReindexing (printedDiagramSpec S)}
    (parts : ℕ→Set ℕ) (score : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈parts i, k≤n ∧ ∀ t∈p, score (printedTrialEval n t.1)=t.2)
    (R : PrintedConcretePairReadback S hc tag E Q (fun r l B=>score (printedLookupKey tag r l B)) k x y P F)
    (hT : ∀ r l (u v : PrintedRestrictionCode),u≠v→∃ n,
      score (printedLookupKey tag r (n::l) u)≠score (printedLookupKey tag r (n::l) v))
    (gap : PrintedWidthTwo (L:=L) a) (hP : Prefix (printedDiagramSpec S) k.1 x y)
    (r : Rank a) (hr : r.1=k.1+1) (b : Bool) (w : (scheduleNode S r).physicalParent)
    (K : ActiveClassKind P.occurs b) (avoid : Finset ℕ)
    (A : Finset (PrintedRawPairSource (a:=a))) (pick : Rank a→ℕ→ℕ)
    (hCommon : ∀ j,(⟨b,k,j⟩ : PrintedRawPairSource)∈A → P.splitCommonRaw S k b j→
      P.splitCommonRaw S k b (pick k j)) :
    let C := printedConcreteMasterCorpus S hc tag E Q (fun r l B=>score (printedLookupKey tag r l B))
    let z := fun b=>(F b).map (if b then C y else C x)
    PrintedRoleTrialBase (S:=S) (P:=P) (k:=k) (·∉avoid)
      (fun i=>printedFirstClassPort S P k r hr.symm b A pick
        (printedRawFirstClassSlot S P k r hr b w K i)) z := by
  intro C z bits consistent N
  let raw := printedRawFirstClassSlot S P k r hr b w K
  let key := P.firstClassKey S k r hr b
  have hKey (i : ℕ) : key (raw i)=((scheduleNode S r).physicalParentCode w,K.1,i) :=
    printedRawFirstClassSlot_class S P k r hr b w K i
  have hp₀ : (actualPairRankPosition S P k r b (raw 0)).1=w :=
    congrArg Prod.fst ((actualPairRankPosition S P k r b).apply_symm_apply _)
  let Used := (N∪avoid).image raw
  obtain ⟨probe,hProbe⟩ := Infinite.exists_notMem_finset avoid
  let Lo := ↥(A.filter fun d=>d.side=b ∧ d.rank=k ∧ P.splitCommonRaw S k b d.index)
  let Up := ↥(A.filter fun d=>d.side=b ∧ r.1+1=d.rank.1 ∧ (!(P.privatePart b))=true)
  have loCommon (v : Lo) : P.splitCommonRaw S k b (pick k v.1.index) := by
    have H := Finset.mem_filter.mp v.2
    have E : (⟨b,k,v.1.index⟩ : PrintedRawPairSource)=v.1 := by
      rcases v with ⟨⟨b',k',n⟩,_⟩
      exact congrArg₂ (fun s t=>(⟨s,t,n⟩ : PrintedRawPairSource)) H.2.1.symm H.2.2.1.symm
    exact hCommon _ (E.symm ▸ H.1) H.2.2.2
  have sameLo (j l : Lo) (e : pick k j.1.index=pick k l.1.index) : bits (.inl j)=bits (.inl l) := by
    apply consistent probe hProbe
    change (⟨b,k,r,hr.symm,raw probe,pick k j.1.index⟩ : PrintedChartBitPort a).owner S P k=
      (⟨b,k,r,hr.symm,raw probe,pick k l.1.index⟩ : PrintedChartBitPort a).owner S P k
    rw [e]
  obtain ⟨lo,hLo,hLrepr,hLs⟩ := finiteFirst_trial_packet (fun j : Lo=>pick k j.1.index) id
    (fun j=>bits (.inl j)) sameLo
  have loH (j : ℕ×Bool) (hj : j∈lo) : P.splitCommonRaw S k b j.1 := by
    obtain ⟨v,rfl⟩ := hLrepr j hj
    exact loCommon v
  have newIndex (i : ℕ) (hParent : (actualPairRankPosition S P k r b i).1=w)
      (hKind : (P.classDigitRaw S k r hr b i).1.1=(P.classDigitRaw S k r hr b (raw 0)).1.1)
      (hAvoid : ∀ j∈Used,key i≠key j) :
      ∃ m∉N∪avoid,key (raw m)=key i := by
    let m := (key i).2.2
    have hE : key (raw m)=key i := by
      rw [hKey]
      apply Prod.ext (congrArg (scheduleNode S r).physicalParentCode hParent.symm)
      exact Prod.ext ((firstClassSlot_kind (S:=S) r hr b w K 0).symm.trans hKind.symm) rfl
    exact ⟨m,fun H=>hAvoid _ (Finset.mem_image_of_mem raw H) hE.symm,hE⟩
  have lowerScores (i m : ℕ) (hm : key (raw m)=key i)
      (hRead : ∀ j∈lo,occurrenceReadRaw P S k z (.bit b k r hr.symm i j.1)=j.2) (j : Lo) :
      ((printedFirstClassPort S P k r hr.symm b A pick (raw m)) (.inl j)).value S P k z=bits (.inl j) := by
    obtain ⟨p,hp,hK,hB⟩ := hLs j
    let a₀ : PrintedChartBitPort a := ⟨b,k,r,hr.symm,raw m,pick k j.1.index⟩
    let a₁ : PrintedChartBitPort a := ⟨b,k,r,hr.symm,i,pick k j.1.index⟩
    apply Eq.trans (a₀.value_eq_of_owner S P k z R.compatible a₁ (firstClass_lower_owner r hr b hm (loCommon j)))
    change occurrenceReadRaw P S k z (.bit b k r hr.symm i (pick k j.1.index))=bits (.inl j)
    dsimp only [id] at hK
    rw [←hK,←hB]
    exact hRead p hp
  by_cases hlt : r.1+1<a
  · let t : Rank a := ⟨r.1+1,hlt⟩
    obtain ⟨p,hlt',hShape⟩ := shape_at_successor (q:=r) (r:=t) rfl ((printedDiagramSpec S).shape t)
    have hOrdinal : t.1=k.1+2 := by change r.1+1=k.1+2; rw [hr,add_assoc,one_add_one_eq_two]
    have hRank (v : Up) : v.1.rank=t := Subtype.ext ((Finset.mem_filter.mp v.2).2.2.1.symm)
    let kind := (P.classDigitRaw S k r hr b (raw 0)).1.1
    let KU := printedFirstClassUpperPhysicalKey S P k t hOrdinal b kind
    have hEqKind (m : ℕ) : (P.classDigitRaw S k r hr b (raw m)).1.1=kind :=
      (firstClassSlot_kind (S:=S) r hr b w K m).trans (firstClassSlot_kind (S:=S) r hr b w K 0).symm
    have eqUp (m : ℕ) (v l : Up) (e : KU (pick t v.1.index)=KU (pick t l.1.index)) :
        ((printedFirstClassPort S P k r hr.symm b A pick (raw m)) (.inr v)).owner S P k=
          ((printedFirstClassPort S P k r hr.symm b A pick (raw m)) (.inr l)).owner S P k := by
      have H := firstClass_upper_owner r t hr hOrdinal rfl b (raw m) (pick t v.1.index) (pick t l.1.index)
        (by rw [hEqKind];exact e)
      change (⟨b,r,v.1.rank,_,pick v.1.rank v.1.index,raw m⟩ : PrintedChartBitPort a).owner S P k=
        (⟨b,r,l.1.rank,_,pick l.1.rank l.1.index,raw m⟩ : PrintedChartBitPort a).owner S P k
      have E (t₀ t₁ : Rank a) (h₀ : r.1+1=t₀.1) (h₁ : r.1+1=t₁.1) (e₀ : t₀=t) (e₁ : t₁=t) :
          (⟨b,r,t₀,h₀,pick t₀ v.1.index,raw m⟩ : PrintedChartBitPort a).owner S P k=
            (⟨b,r,t₁,h₁,pick t₁ l.1.index,raw m⟩ : PrintedChartBitPort a).owner S P k := by
        subst t₀; subst t₁; exact H
      exact E _ _ _ _ (hRank v) (hRank l)
    obtain ⟨up,hUp,hUrepr,hUs⟩ := finiteFirst_trial_packet (fun j : Up=>pick t j.1.index) KU
      (fun j=>bits (.inr j)) (fun j l e=>consistent probe hProbe _ _ (eqUp probe j l e))
    have hS : up≠[]→P.privatePart b=false := by
      intro hne
      obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil up hne
      obtain ⟨j,_⟩ := hUrepr e he
      have H := (Finset.mem_filter.mp j.2).2.2.2
      cases e : P.privatePart b with
      | false => rfl
      | true => rw [e] at H; contradiction
    obtain ⟨i,hPa,hKind,hAvoid,hRead,hHigh⟩ :=
      R.newFirstClass_with_upper parts score hA hT gap hP r t hr hOrdinal rfl hlt' p hShape
        b w (raw 0) hp₀ lo hLo loH up hS hUp Used 0
    obtain ⟨m,hm,hM⟩ := newIndex i hPa hKind hAvoid
    refine ⟨m,fun H=>hm (Finset.mem_union_right _ H),fun H=>hm (Finset.mem_union_left _ H),?_⟩
    intro j
    cases j with
    | inl j => exact lowerScores i m hM hRead j
    | inr j =>
      obtain ⟨e,he,hKe,hB⟩ := hUs j
      have hI : raw m=i := firstClassSlot_on_singleton r hr b w K m i
        (Finset.mem_filter.mp j.2).2.2.2 (hM.symm.trans (hKey m))
      let a₀ : PrintedChartBitPort a := ⟨b,r,j.1.rank,(Finset.mem_filter.mp j.2).2.2.1,pick j.1.rank j.1.index,raw m⟩
      let a₁ : PrintedChartBitPort a := ⟨b,r,t,rfl,pick t j.1.index,raw m⟩
      let a₂ : PrintedChartBitPort a := ⟨b,r,t,rfl,e.1,raw m⟩
      have E (s : Rank a) (h : r.1+1=s.1) (e : s=t) :
          (⟨b,r,s,h,pick s j.1.index,raw m⟩ : PrintedChartBitPort a)=a₁ := by subst s; rfl
      change a₀.value S P k z=_
      rw [show a₀=a₁ from E _ _ (hRank j)]
      have owner : a₁.owner S P k=a₂.owner S P k :=
        firstClass_upper_owner r t hr hOrdinal rfl b (raw m) (pick t j.1.index) e.1
          (by rw [hEqKind]; exact hKe.symm)
      rw [a₁.value_eq_of_owner S P k z R.compatible a₂ owner]
      change occurrenceReadRaw P S k z (.bit b r t _ e.1 (raw m))=_
      rw [hI,←hB]
      exact hHigh e he
  · obtain ⟨i,hPa,hKind,hAvoid,hRead⟩ :=
      R.terminal_newFirstClass parts score hA hT gap hP r hr b w (raw 0) hp₀ lo hLo loH Used 0
    obtain ⟨m,hm,hM⟩ := newIndex i hPa hKind hAvoid
    refine ⟨m,fun H=>hm (Finset.mem_union_right _ H),fun H=>hm (Finset.mem_union_left _ H),?_⟩
    intro j
    cases j with
    | inl j => exact lowerScores i m hM hRead j
    | inr j => exact (hlt (((Finset.mem_filter.mp j.2).2.2.1).trans_lt j.1.rank.2)).elim

end PrintedConcretePairReadback
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedConcretePairReadback.firstClassSlot_on_singleton
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedConcretePairReadback.firstClass_upper_owner

#print axioms InvariantsUniversality.Chapter4.Interval.PrintedConcretePairReadback.concreteFirstClassRole
