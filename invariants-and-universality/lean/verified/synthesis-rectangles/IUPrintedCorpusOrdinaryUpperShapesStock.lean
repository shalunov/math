import IUPrintedCorpusOrdinaryAllPortsStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

set_option maxHeartbeats 2000000 in
/-- Finite upper tests can follow any compulsory fixed word and
any nominated finite block of fresh letters. Whole upper records forbid
an alias, and legal finite tests already distinguish every selected one. -/
theorem printedUpperPorts_prepare_after_prefix {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (r t : Rank a) (hts : r.1+1=t.1) (htl : r.1<t.1)
    (p' : Option (ParentSpec t)) (ht : (printedDiagramSpec S).shape t=.successor ⟨r,htl⟩ hts p')
    (x : Diagram (printedDiagramSpec S))
    (V probe : List (PrintedAlphabetName (printedDiagramSpec S) r))
    (high : List ℕ) (hHigh : high.Nodup) :
    let D := printedDiagramSpec S
    ∃ W : List ℕ, (∀ j∈W, firstAlphabetOccurrence D L hc (E.read r) x j=j) ∧
      probe.length≤W.length ∧
        (high.map (fun i => printedLiteralRestriction D t r hts htl p' ht x
          (printedLiteralSuccessorFields_at S hc E t r p' x i) (V++W.map (E.read r)))).Nodup := by
  let D := printedDiagramSpec S
  let fld := printedLiteralSuccessorFields_at S hc E t r p' x
  let ref (i : ℕ) (U : List (PrintedAlphabetName D r)) := printedLiteralRestriction D t r hts htl p' ht x (fld i) U
  let shared : PrintedPairedFiniteWord D x x r := ⟨(probe,probe),List.forall₂_same.mpr
    (fun e _=>alphabetNameEq_refl D L hc x e)⟩
  let bank := (high.flatMap (fun i=>high.map (fun j=>((false,i),(false,j))))).filter
    (fun q => decide (q.1.2≠q.2.2))
  have hNeg (i j : ℕ) (he : i≠j) :
      printedSharedSideKey S hc E t r hts htl p' ht x x (false,i) ≠
        printedSharedSideKey S hc E t r hts htl p' ht x x (false,j) := by
    exact fun hK=>he (printedSharedClass_left_injective_of_no_private S hc E t r hts htl p' ht x x
      (fun q=>⟨q,alphabetNameEq_refl D L hc x q⟩) hK)
  have hBank : ∀ pr∈bank, printedSharedSideKey S hc E t r hts htl p' ht x x pr.1 ≠
      printedSharedSideKey S hc E t r hts htl p' ht x x pr.2 := by
    intro q hq
    obtain ⟨hMem,hNo⟩ := List.mem_filter.mp hq
    obtain ⟨i,_,hI⟩ := List.mem_flatMap.mp hMem
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hI
    exact hNeg i j (of_decide_eq_true hNo)
  obtain ⟨suffix,hSuffix⟩ := printedSharedSideKey_finite_joint_separation S hc E t r hts htl p' ht x x bank hBank shared
  let exactWord := probe++suffix.1.1
  let W := printedCanonicalTestNumbers D L hc E x exactWord
  let W' := W.map (E.read r)
  obtain ⟨hW,hNames⟩ := printedCanonicalTestNumbers_spec D L hc E x exactWord
  change List.Forall₂ (AlphabetNameEq D x x) exactWord W' at hNames
  have hLen : probe.length ≤ W.length := by
    have h := hNames.length_eq
    dsimp only [exactWord,W'] at h
    rw [List.length_append,List.length_map] at h
    omega
  refine ⟨W,hW,hLen,?_⟩
  refine List.Nodup.map_on ?_ hHigh
  intro i hi j hj he
  by_contra hNe
  have hMem : ((false,i),(false,j))∈bank := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨j,hj,rfl⟩⟩,decide_eq_true hNe⟩
  have hh : ref i exactWord≠ref j exactWord := hSuffix _ hMem
  have drop (i : ℕ) : printedDropRestriction V.length (ref i (V++W'))=ref i W' :=
    printedRestriction_drop D t r hts htl p' ht x (fld i) V W'
  have hCut : ref i W'=ref j W' := (drop i).symm.trans
    ((congrArg (printedDropRestriction V.length) he).trans (drop j))
  have move (i : ℕ) : ref i exactWord=ref i W' :=
    printedLiteralRestriction_semantic D L hc t r hts htl p' ht ((prefixEquivalence L hc D t.1).refl x)
      (printedLiteralFieldsCorrespond_refl D L hc x (fld i)) hNames
  exact hh ((move i).trans (hCut.trans (move j).symm))


end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedUpperPorts_prepare_after_prefix

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

theorem printedUpperOnlyTrialPattern_legal {a : Ordinal.{u}} (tag : Rank a↪ℕ)
    (t : Rank a) (ℓ : List ℕ) (J : List (PrintedRestrictionCode×Bool))
    (h : (J.map Prod.fst).Nodup) :
    PrintedTrialLegal (J.map (fun q=>(printedLookupVariableLabel tag t ℓ q.1,q.2))) := by
  constructor
  · intro q hq
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hq
    exact ⟨0,by simp [printedLookupVariableLabel]⟩
  · refine ⟨0,fun n _=>?_⟩
    have hf : Injective (fun R : PrintedRestrictionCode=>printedLookupKey tag t (n::ℓ) R) := by
      intro A B he
      have h : (t,n::ℓ,A)=(t,n::ℓ,B) := printedLookupKey_injective tag he
      exact congrArg (fun args : Rank a × List ℕ × PrintedRestrictionCode=>args.2.2) h
    simpa only [List.map_map,Function.comp_def,printedLookupVariableLabel_eval] using h.map hf

set_option maxHeartbeats 1700000 in
/-- Literal limit-slot donation: preserve an arbitrary prescribed
finite branch prefix, fulfill all specified next-rank bits at the
same new path, and avoid every previously used limit slot. -/
theorem printedActualCorpus_ordinary_limit_trial {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (parts : ℕ→Set ℕ) (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈parts i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (r : Rank a) (hr : IsSuccLimit r.1) (t : Rank a)
    (hts : r.1+1=t.1) (htl : r.1<t.1) (p' : Option (ParentSpec t))
    (ht : (printedDiagramSpec S).shape t=.successor ⟨r,htl⟩ hts p')
    (x : Diagram (printedDiagramSpec S)) (part : ℕ) (old W : List ℕ)
    (hW : ∀ j∈W, firstAlphabetOccurrence (printedDiagramSpec S) L hc (E.read r) x j=j)
    (upper : List (ℕ×Bool)) (F : Finset ℕ)
    (hKey : let D := printedDiagramSpec S
      let V := List.ofFn (fun n : Fin old.length =>
        let s := (scheduleLadder L r hr n.1).1
        (renderedPrintedOutput S hc E x s (renderedFinitePrefixNode old n (S.words r))).word.map
          (fun e=>printedNameLift D s e r (scheduleLadder L r hr n.1).2.le))
      let word := V.flatten++W.map (E.read r)
      ((upper.map (fun q=>printedLiteralRestriction D t r hts htl p' ht x
        (printedLiteralSuccessorFields_at S hc E t r p' x q.1) word)).Nodup)) :
    let D := printedDiagramSpec S
    let T := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
    let C := printedConcreteMasterCorpus S hc tag E Q T x
    ∃ i∉F, (∃ m∈parts part,
      printedWordBodyRoster D L hc (E.read r) (List ℕ) x i=(old,m,W)) ∧
      (∀ n (hn : n<old.length),
        (Eq.mp (congrArg Shape.Entry (scheduleShape_limit S r hr)) (C r i) : ℕ→ℕ) n=old[n]'hn) ∧
      (∀ q∈upper, (Eq.mp (congrArg Shape.Entry ht) (C t q.1) : ℕ→Bool) i=q.2) := by
  let D := printedDiagramSpec S
  let T := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
  let C := printedConcreteMasterCorpus S hc tag E Q T x
  let f := printedWordBodyRoster D L hc (E.read r) (List ℕ) x
  let Z := fun n : Fin old.length =>
    renderedPrintedOutput S hc E x (scheduleLadder L r hr n.1).1
      (renderedFinitePrefixNode old n (S.words r))
  let V := List.ofFn (fun n : Fin old.length =>
    (Z n).word.map (fun e=>printedNameLift D (scheduleLadder L r hr n.1).1 e r (scheduleLadder L r hr n.1).2.le))
  let word := V.flatten++W.map (E.read r)
  let tail := [W.length,old.length] ++ (List.ofFn (fun n=>(Z n).label)).flatMap (fun l=>l.length::l)
  let high := fun q : ℕ×Bool => (printedLiteralRestriction D t r hts htl p' ht x
      (printedLiteralSuccessorFields_at S hc E t r p' x q.1) word,q.2)
  let bank := (upper.map high).map (fun q=>(printedLookupVariableLabel tag t tail q.1,q.2))
  have hL : PrintedTrialLegal bank := by
    apply printedUpperOnlyTrialPattern_legal
    simpa only [high,List.map_map,Function.comp_def] using hKey
  let used := F.image (fun i=>(f i).2.1)
  obtain ⟨m,hm,hk,hScore⟩ := hA part bank (used.sup id+1) hL
  have hBody : (old,m,W)∈range f := by
    rw [(printedWordBodyRoster_bijective D L hc (E.read r) (List ℕ) x).2]
    exact hW
  obtain ⟨i,hI⟩ := hBody
  have hFresh : i∉F := by
    intro he
    have hx : (f i).2.1∈used := Finset.mem_image_of_mem _ he
    have hh : m∈used := by rwa [hI] at hx
    exact (not_le_of_gt (Nat.lt_add_one _)) (hk.trans (Finset.le_sup (f:=id) hh))
  have hRender : renderedPrintedOutput S hc E x r i =
      renderPrintedLimit E (old,m,W) (List.ofFn (fun n=>(Z n).label)) V := by
    rw [renderedPrintedOutput_limit_data S hc E r hr x i]
    have hh (b : NumberedWordBody (List ℕ)) :
        b=(old,m,W) → renderPrintedLimit E b
          (List.ofFn (fun n : Fin b.1.length => (renderedPrintedOutput S hc E x
            (scheduleLadder L r hr n.1).1 (renderedFinitePrefixNode b.1 n (S.words r))).label))
          (List.ofFn (fun n : Fin b.1.length => (renderedPrintedOutput S hc E x
            (scheduleLadder L r hr n.1).1 (renderedFinitePrefixNode b.1 n (S.words r))).word.map
              (fun e=>printedNameLift D (scheduleLadder L r hr n.1).1 e r (scheduleLadder L r hr n.1).2.le))) =
          renderPrintedLimit E (old,m,W) (List.ofFn (fun n=>(Z n).label)) V := by
      intro he
      subst b
      rfl
    exact hh (f i) hI
  refine ⟨i,hFresh,⟨m,hm,hI⟩,?_,?_⟩
  · intro n hn
    change (Eq.mp (congrArg Shape.Entry (scheduleShape_limit S r hr)) (C r i) : ℕ→ℕ) n=old[n]'hn
    rw [printedConcreteMasterCorpus_limit_read S hc tag E Q T r hr x i]
    have hz : ∀ hn : n<(f i).1.length,
        printedDirectCorpusLimitPath S hc tag E r hr x i n=(f i).1[n]'hn :=
      fun hnt=>printedDirectCorpusLimitPath_beforePrefix S hc tag E r hr x i n hnt
    rw [hI] at hz
    exact hz hn
  · intro q hq
    have hMem : (printedLookupVariableLabel tag t tail (high q).1,(high q).2)∈bank :=
      List.mem_map_of_mem (List.mem_map_of_mem hq)
    have he := hScore _ hMem
    rw [printedLookupVariableLabel_eval] at he
    change (Eq.mp (congrArg Shape.Entry ht) (C t q.1) : ℕ→Bool) i=q.2
    rw [printedConcreteMasterCorpus_succ_read S hc tag E Q T t r hts htl p' ht x q.1 i]
    unfold printedCorpusSuccessorBit
    dsimp only
    rw [hRender]
    exact he

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedActualCorpus_ordinary_limit_trial
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

set_option maxHeartbeats 1600000 in
/-- A genuinely new ordinary bottom record meets the assigned
payload cylinder and all requested upper bits, stays outside a
finite used roster, and has a nonempty word so it is never reserved. -/
theorem printedActualCorpus_ordinary_bottom_trial {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (parts : ℕ→Set ℕ) (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈parts i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (r : Rank a) (hr : r.1=0)
    (hb : (printedDiagramSpec S).shape r=.base hr)
    (t : Rank a) (hts : r.1+1=t.1) (htl : r.1<t.1) (p : Option (ParentSpec t))
    (ht : (printedDiagramSpec S).shape t=.successor ⟨r,htl⟩ hts p)
    (x : Diagram (printedDiagramSpec S)) (part : ℕ) (W : List ℕ)
    (hW : ∀ j∈W, firstAlphabetOccurrence (printedDiagramSpec S) L hc (E.read r) x j=j)
    (hnonempty : W≠[]) (O : Set PrintedCantor)
    (hO : ∀ m∈parts part, ∀ z, Q.encode m W.length z∈O)
    (upper : List (ℕ×Bool)) (F : Finset ℕ)
    (hKey : ((upper.map (fun q=>printedLiteralRestriction (printedDiagramSpec S) t r hts htl p ht x
        (printedLiteralSuccessorFields_at S hc E t r p x q.1) (W.map (E.read r)))).Nodup)) :
    let D := printedDiagramSpec S
    let T := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
    let C := printedConcreteMasterCorpus S hc tag E Q T x
    ∃ i∉F, (∃ m∈parts part, printedWordBodyRoster D L hc (E.read r) Unit x i=((),m,W)) ∧
      Eq.mp (congrArg Shape.Entry hb) (C r i) ∈ O ∧
      ((printedWordBodyRoster D L hc (E.read r) Unit x i).2.2≠[]) ∧
      (∀ q∈upper, (Eq.mp (congrArg Shape.Entry ht) (C t q.1) : ℕ→Bool) i=q.2) := by
  let D := printedDiagramSpec S
  let T := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
  let C := printedConcreteMasterCorpus S hc tag E Q T x
  let f := printedWordBodyRoster D L hc (E.read r) Unit x
  let word := W.map (E.read r)
  let tail := [W.length]
  let high := fun q : ℕ×Bool => (printedLiteralRestriction D t r hts htl p ht x
      (printedLiteralSuccessorFields_at S hc E t r p x q.1) word,q.2)
  let bank := (upper.map high).map (fun q=>(printedLookupVariableLabel tag t tail q.1,q.2))
  have hL : PrintedTrialLegal bank := by
    apply printedUpperOnlyTrialPattern_legal
    simpa only [high,List.map_map,Function.comp_def] using hKey
  let used := F.image (fun i=>(f i).2.1)
  obtain ⟨m,hm,hk,hScore⟩ := hA part bank (used.sup id+1) hL
  have hBody : (((),m,W) : NumberedWordBody Unit)∈range f := by
    rw [(printedWordBodyRoster_bijective D L hc (E.read r) Unit x).2]
    exact hW
  obtain ⟨i,hI⟩ := hBody
  have hFresh : i∉F := by
    intro he
    have hx : (f i).2.1∈used := Finset.mem_image_of_mem _ he
    have hh : m∈used := by rwa [hI] at hx
    exact (not_le_of_gt (Nat.lt_add_one _)) (hk.trans (Finset.le_sup (f:=id) hh))
  have hRender : renderedPrintedOutput S hc E x r i = renderPrintedBottom E ((),m,W) := by
    rw [renderedPrintedOutput_base_data S hc E r hr hb x i]
    exact congrArg (renderPrintedBottom E) hI
  refine ⟨i,hFresh,⟨m,hm,hI⟩,?_,?_,?_⟩
  · change Eq.mp (congrArg Shape.Entry hb) (C r i) ∈ O
    rw [printedConcreteMasterCorpus_base_read S hc tag E Q T r hr hb x i]
    change printedBottomBodyReal S E Q r hr hb x (f i) ∈ O
    rw [hI]
    exact hO m hm _
  · change (f i).2.2≠[]
    rwa [hI]
  · intro q hq
    have hMem : (printedLookupVariableLabel tag t tail (high q).1,(high q).2)∈bank :=
      List.mem_map_of_mem (List.mem_map_of_mem hq)
    have he := hScore _ hMem
    rw [printedLookupVariableLabel_eval] at he
    change (Eq.mp (congrArg Shape.Entry ht) (C t q.1) : ℕ→Bool) i=q.2
    rw [printedConcreteMasterCorpus_succ_read S hc tag E Q T t r hts htl p ht x q.1 i]
    unfold printedCorpusSuccessorBit
    dsimp only
    rw [hRender]
    exact he

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedActualCorpus_ordinary_bottom_trial
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

theorem printedActualCorpus_ordinary_limit_donor {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (parts : ℕ→Set ℕ) (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈parts i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (r : Rank a) (hr : IsSuccLimit r.1) (t : Rank a)
    (hts : r.1+1=t.1) (htl : r.1<t.1) (p' : Option (ParentSpec t))
    (ht : (printedDiagramSpec S).shape t=.successor ⟨r,htl⟩ hts p')
    (x : Diagram (printedDiagramSpec S)) (part : ℕ) (old : List ℕ)
    (upper : List (ℕ×Bool)) (F : Finset ℕ)
    (hUpper : (upper.map Prod.fst).Nodup) :
    let D := printedDiagramSpec S
    let T := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
    let C := printedConcreteMasterCorpus S hc tag E Q T x
    ∃ i∉F, (∃ (m : ℕ) (W : List ℕ), m∈parts part ∧
      printedWordBodyRoster D L hc (E.read r) (List ℕ) x i=(old,m,W)) ∧
      (∀ n (hn : n<old.length),
        (Eq.mp (congrArg Shape.Entry (scheduleShape_limit S r hr)) (C r i) : ℕ→ℕ) n=old[n]'hn) ∧
      (∀ q∈upper, (Eq.mp (congrArg Shape.Entry ht) (C t q.1) : ℕ→Bool) i=q.2) := by
  let D := printedDiagramSpec S
  let V := List.ofFn (fun n : Fin old.length =>
    let s := (scheduleLadder L r hr n.1).1
    (renderedPrintedOutput S hc E x s (renderedFinitePrefixNode old n (S.words r))).word.map
      (fun e=>printedNameLift D s e r (scheduleLadder L r hr n.1).2.le))
  obtain ⟨W,hW,_,hK⟩ := printedUpperPorts_prepare_after_prefix S hc E r t hts htl p' ht x
    V.flatten [] (upper.map Prod.fst) hUpper
  obtain ⟨i,hi,⟨m,hm,hB⟩,hP,hQ⟩ := printedActualCorpus_ordinary_limit_trial S hc tag E Q parts A hA
    r hr t hts htl p' ht x part old W hW upper F
      (by simpa only [List.map_map,Function.comp_def] using hK)
  exact ⟨i,hi,⟨m,W,hm,hB⟩,hP,hQ⟩

theorem printedActualCorpus_ordinary_bottom_donor {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (parts : ℕ→Set ℕ) (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈parts i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (r : Rank a) (hr : r.1=0)
    (hb : (printedDiagramSpec S).shape r=.base hr)
    (t : Rank a) (hts : r.1+1=t.1) (htl : r.1<t.1) (p : Option (ParentSpec t))
    (ht : (printedDiagramSpec S).shape t=.successor ⟨r,htl⟩ hts p)
    (x : Diagram (printedDiagramSpec S)) (part : ℕ) (O : Set PrintedCantor)
    (hO : ∀ m∈parts part, ∀ n z, Q.encode m n z∈O)
    (upper : List (ℕ×Bool)) (F : Finset ℕ)
    (hUpper : (upper.map Prod.fst).Nodup) :
    let D := printedDiagramSpec S
    let T := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
    let C := printedConcreteMasterCorpus S hc tag E Q T x
    ∃ i∉F, (∃ (m : ℕ) (W : List ℕ), m∈parts part ∧ printedWordBodyRoster D L hc (E.read r) Unit x i=((),m,W)) ∧
      Eq.mp (congrArg Shape.Entry hb) (C r i) ∈ O ∧
      ((printedWordBodyRoster D L hc (E.read r) Unit x i).2.2≠[]) ∧
      (∀ q∈upper, (Eq.mp (congrArg Shape.Entry ht) (C t q.1) : ℕ→Bool) i=q.2) := by
  obtain ⟨W,hW,hL,hK⟩ := printedUpperPorts_prepare_after_prefix S hc E r t hts htl p ht x
    [] [.dummy r] (upper.map Prod.fst) hUpper
  have hNon : W≠[] := by
    intro hh
    rw [hh] at hL
    exact Nat.not_succ_le_zero _ hL
  obtain ⟨i,hi,⟨m,hm,hB⟩,hO',hW',hQ⟩ := printedActualCorpus_ordinary_bottom_trial
    S hc tag E Q parts A hA r hr hb t hts htl p ht x part W hW hNon O
    (fun m hm z => hO m hm W.length z) upper F
    (by simpa only [List.nil_append,List.map_map,Function.comp_def] using hK)
  exact ⟨i,hi,⟨m,W,hm,hB⟩,hO',hW',hQ⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedActualCorpus_ordinary_limit_donor
#print axioms InvariantsUniversality.Chapter4.Interval.printedActualCorpus_ordinary_bottom_donor
