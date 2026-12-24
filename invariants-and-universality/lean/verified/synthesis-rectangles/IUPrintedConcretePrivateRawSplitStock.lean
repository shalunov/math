import IUPrintedConcreteNormalizedOrdinaryStock
import IUPrintedCorpusPairedCommonSuccessorStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000

theorem printedOrdinaryTrial_prepare_seeded_ports {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (s r t : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1)
    (p : Option (ParentSpec r)) (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (hts : r.1+1=t.1) (htl : r.1<t.1)
    (p' : Option (ParentSpec t)) (ht : (printedDiagramSpec S).shape t=.successor ⟨r,htl⟩ hts p')
    (x : Diagram (printedDiagramSpec S)) (parent : ℕ)
    (seed : List (PrintedAlphabetName (printedDiagramSpec S) r)) (low high : List ℕ) (hLow : low.Nodup) (hHigh : high.Nodup) :
    let D := printedDiagramSpec S
    let P := printedCatalogueParentData S hc E r p x parent
    ∃ W : List ℕ, (∀ j∈W, firstAlphabetOccurrence D L hc (E.read r) x j=j) ∧
      (∀ d∈seed,∃ e∈W.map (E.read r),AlphabetNameEq D x x d e) ∧
      (low.map (fun i =>
        let A := renderedPrintedOutput S hc E x s i
        (A.label,(printedLiteralRestriction D r s hs hlt p h x (0,P.1,P.2,W.map (E.read r),[]) A.word).2))).Nodup ∧
      (high.map (fun i => printedLiteralRestriction D t r hts htl p' ht x
        (printedLiteralSuccessorFields_at S hc E t r p' x i) (P.2++W.map (E.read r)))).Nodup := by
  let D := printedDiagramSpec S
  let P := printedCatalogueParentData S hc E r p x parent
  let mark : printedAllowsMarker D r s := by rw [printedAllowsMarker,h]
  let lower := fun i=>renderedPrintedOutput S hc E x s i
  let fld := printedLiteralSuccessorFields_at S hc E t r p' x
  let ref (i : ℕ) (U : List (PrintedAlphabetName D r)) := printedLiteralRestriction D t r hts htl p' ht x (fld i) U
  let probe : List (PrintedAlphabetName D r) := seed++low.flatMap (fun i=>(lower i).word.map (fun e=>PrintedAlphabetName.marker mark e))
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
  refine ⟨W,hW,?_ ,?_ ,?_⟩
  · intro d hd
    exact printedForall₂_exists_left hNames d (List.mem_append_left _ (List.mem_append_left _ hd))
  · refine List.Nodup.map_on ?_ hLow
    intro i hi j hj hEq
    have hLabel : (lower i).label=(lower j).label := congrArg Prod.fst hEq
    have hEq' :
        (printedLiteralRestriction D r s hs hlt p h x (0,P.1,P.2,W',[]) (lower i).word).2 =
        (printedLiteralRestriction D r s hs hlt p h x (0,P.1,P.2,W',[]) (lower j).word).2 :=
      by simpa only using (Prod.mk.inj hEq).2
    have hProf : printedSuccessorWordProfile D r s hs hlt p h x W' (lower i).word =
        printedSuccessorWordProfile D r s hs hlt p h x W' (lower j).word :=
      congrArg (fun q => q.2.2.1) hEq'
    have moved (i : ℕ) :
        printedSuccessorWordProfile D r s hs hlt p h x exactWord (lower i).word =
          printedSuccessorWordProfile D r s hs hlt p h x W' (lower i).word :=
      printedSuccessorWordProfile_semantic D L hc r s hs hlt p h ((prefixEquivalence L hc D r.1).refl x)
        hNames (List.forall₂_same.mpr (fun e _=>alphabetNameEq_refl D L hc x e))
    have marks (e : PrintedAlphabetName D s) (he : e∈(lower i).word++(lower j).word) :
        (.marker mark e : PrintedAlphabetName D r)∈exactWord := by
      apply List.mem_append_left
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      rcases List.mem_append.mp he with he|he
      · exact ⟨i,hi,List.mem_map.mpr ⟨e,he,rfl⟩⟩
      · exact ⟨j,hj,List.mem_map.mpr ⟨e,he,rfl⟩⟩
    have hjoint := printedMarkerProbes_determine_ordered_lower_word D L hc r s hs hlt p h x exactWord
      (lower i).word (lower j).word mark marks ((moved i).trans (hProf.trans (moved j).symm))
    exact printedRenderedOutput_identifies_slot S hc E s x i j hLabel hjoint
  · refine List.Nodup.map_on ?_ hHigh
    intro i hi j hj he
    by_contra hNe
    have hMem : ((false,i),(false,j))∈bank := by
      apply List.mem_filter.mpr
      exact ⟨List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨j,hj,rfl⟩⟩,decide_eq_true hNe⟩
    have hh : ref i exactWord≠ref j exactWord := hSuffix _ hMem
    have drop (i : ℕ) : printedDropRestriction P.2.length (ref i (P.2++W'))=ref i W' :=
      printedRestriction_drop D t r hts htl p' ht x (fld i) P.2 W'
    have hCut : ref i W'=ref j W' := (drop i).symm.trans
      ((congrArg (printedDropRestriction P.2.length) he).trans (drop j))
    have move (i : ℕ) : ref i exactWord=ref i W' :=
      printedLiteralRestriction_semantic D L hc t r hts htl p' ht ((prefixEquivalence L hc D t.1).refl x)
        (printedLiteralFieldsCorrespond_refl D L hc x (fld i)) hNames
    exact hh ((move i).trans (hCut.trans (move j).symm))


theorem printedUpperPorts_prepare_seeded_after_prefix {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (r t : Rank a) (hts : r.1+1=t.1) (htl : r.1<t.1)
    (p' : Option (ParentSpec t)) (ht : (printedDiagramSpec S).shape t=.successor ⟨r,htl⟩ hts p')
    (x : Diagram (printedDiagramSpec S))
    (V probe : List (PrintedAlphabetName (printedDiagramSpec S) r))
    (high : List ℕ) (hHigh : high.Nodup) :
    let D := printedDiagramSpec S
    ∃ W : List ℕ, (∀ j∈W, firstAlphabetOccurrence D L hc (E.read r) x j=j) ∧
      (∀ d∈probe,∃ e∈W.map (E.read r),AlphabetNameEq D x x d e) ∧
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
  refine ⟨W,hW,?_,?_⟩
  · intro d hd
    exact printedForall₂_exists_left hNames d (List.mem_append_left _ hd)
  · refine List.Nodup.map_on ?_ hHigh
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
#print axioms InvariantsUniversality.Chapter4.Interval.printedOrdinaryTrial_prepare_seeded_ports
#print axioms InvariantsUniversality.Chapter4.Interval.printedUpperPorts_prepare_seeded_after_prefix

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000 in
/-- Terminal bottom donation in the chosen pool, avoiding all reserved empty words. -/
theorem printedActualCorpus_terminal_bottom_seeded_donor {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (parts : ℕ→Set ℕ) (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈parts i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (r : Rank a) (hr : r.1=0)
    (hb : (printedDiagramSpec S).shape r=.base hr)
    (x : Diagram (printedDiagramSpec S)) (part : ℕ) (O : Set PrintedCantor)
    (W : List ℕ) (hW : ∀ n∈W,firstAlphabetOccurrence (printedDiagramSpec S) L hc (E.read r) x n=n)
    (hnonempty : W≠[])
    (hO : ∀ m∈parts part, ∀ n z, Q.encode m n z∈O) (F : Finset ℕ) :
    let D := printedDiagramSpec S
    let T := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
    let C := printedConcreteMasterCorpus S hc tag E Q T x
    ∃ i∉F, (∃ (m : ℕ), m∈parts part ∧ printedWordBodyRoster D L hc (E.read r) Unit x i=((),m,W)) ∧
      Eq.mp (congrArg Shape.Entry hb) (C r i) ∈ O ∧
      ((printedWordBodyRoster D L hc (E.read r) Unit x i).2.2≠[]) := by
  let D := printedDiagramSpec S
  let T := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
  let C := printedConcreteMasterCorpus S hc tag E Q T x
  let f := printedWordBodyRoster D L hc (E.read r) Unit x
  let used := F.image (fun i=>(f i).2.1)
  obtain ⟨m,hm,hk,hScore⟩ := hA part [] (used.sup id+1) (by simp [PrintedTrialLegal])
  have hBody : (((),m,W) : NumberedWordBody Unit)∈range f := by
    rw [(printedWordBodyRoster_bijective D L hc (E.read r) Unit x).2]
    exact hW
  obtain ⟨i,hI⟩ := hBody
  have hFresh : i∉F := by
    intro he
    have hx : (f i).2.1∈used := Finset.mem_image_of_mem _ he
    have hh : m∈used := by rwa [hI] at hx
    exact (not_le_of_gt (Nat.lt_add_one _)) (hk.trans (Finset.le_sup (f:=id) hh))
  refine ⟨i,hFresh,⟨m,hm,hI⟩,?_,?_⟩
  · change Eq.mp (congrArg Shape.Entry hb) (C r i) ∈ O
    rw [printedConcreteMasterCorpus_base_read S hc tag E Q T r hr hb x i]
    change printedBottomBodyReal S E Q r hr hb x (f i) ∈ O
    rw [hI]
    exact hO m hm _ _
  · change (f i).2.2≠[]
    rwa [hI]

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedActualCorpus_terminal_bottom_seeded_donor
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000

theorem printedActualCorpus_terminal_successor_trial_above_register {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (parts : ℕ→Set ℕ) (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈parts i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1)
    (p : Option (ParentSpec r)) (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x : Diagram (printedDiagramSpec S)) (parent part N : ℕ) (W : List ℕ)
    (hW : ∀ j∈W, firstAlphabetOccurrence (printedDiagramSpec S) L hc (E.read r) x j=j)
    (lower : List (ℕ×Bool)) (F : Finset ℕ)
    (hKey : let D := printedDiagramSpec S
      let P := printedCatalogueParentData S hc E r p x parent
      ((lower.map (fun q=>
        let u := renderedPrintedOutput S hc E x s q.1
        (u.label,(printedLiteralRestriction D r s hs hlt p h x (0,P.1,P.2,W.map (E.read r),[]) u.word).2))).Nodup)) :
    let D := printedDiagramSpec S
    let T := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
    let C := printedConcreteMasterCorpus S hc tag E Q T x
    ∃ i∉F, printedHasParent (D:=D) p parent i ∧
      (∃ m∈parts part, N≤m ∧ printedNumberedBodyAt S hc E r s x i=(m,W,[])) ∧
      (∀ q∈lower, (Eq.mp (congrArg Shape.Entry h) (C r i) : ℕ→Bool) q.1=q.2) := by
  let D := printedDiagramSpec S
  let T := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
  let C := printedConcreteMasterCorpus S hc tag E Q T x
  let P := printedCatalogueParentData S hc E r p x parent
  let W' := W.map (E.read r)
  let low := fun q : ℕ×Bool =>
    let u := renderedPrintedOutput S hc E x s q.1
    ((u.label,printedLiteralRestriction D r s hs hlt p h x (0,P.1,P.2,W',[]) u.word),q.2)
  let bank := (lower.map low).map (fun q=>(printedLookupVariableRestriction tag r q.1.1 q.1.2,q.2))
  have hL : PrintedTrialLegal bank := by
    constructor
    · intro q hq
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp hq
      exact ⟨0,by simp [printedLookupVariableRestriction]⟩
    · refine ⟨0,fun n _=>?_⟩
      have hi : Injective (fun q : List ℕ × (List ℕ × PrintedLetterVector × PrintedLetterVector ×
          List (List ℕ × ℕ × PrintedLetterVector)) => printedLookupKey tag r q.1 (n,q.2)) := by
        intro u v he
        have h : (r,u.1,(n,u.2))=(r,v.1,(n,v.2)) := printedLookupKey_injective tag he
        exact Prod.ext (congrArg (fun t : Rank a × List ℕ × PrintedRestrictionCode=>t.2.1) h)
          (congrArg (fun t : Rank a × List ℕ × PrintedRestrictionCode=>t.2.2.2) h)
      have hN := hKey.map hi
      simpa only [bank,low,List.map_map,Function.comp_def,printedLookupVariableRestriction_eval] using hN
  let used := F.image (fun i=>(printedNumberedBodyAt S hc E r s x i).1)
  let k := max N (used.sup id+1)
  obtain ⟨m,hm,hk,hScore⟩ := hA part bank k hL
  have hBody : LegalNumberedSuccessorBody D L hc s r (E.read s) (E.read r) x (m,W,[]) := by
    exact ⟨List.nodup_nil,by simp [numberedLowerNames],by simpa [numberedUpperNames] using hW⟩
  obtain ⟨i,hi,hI⟩ := printedNumberedBody_at_fixed_parent S hc E r s hs hlt p h x parent _ hBody
  obtain ⟨hB,hLabel,hWord⟩ := printedCatalogueSuccessor_body_render S hc E r s hs hlt p h
    x parent i m W hi hI
  have hFresh : i∉F := by
    intro he
    have hFirst : (printedNumberedBodyAt S hc E r s x i).1 = m := congrArg Prod.fst hI
    have hh : m∈used := by
      rw [←hFirst]
      exact Finset.mem_image_of_mem _ he
    have hle : m≤used.sup id := Finset.le_sup (f:=id) hh
    exact (not_le_of_gt (Nat.lt_add_one _)) ((le_max_right N _).trans (hk.trans hle))
  refine ⟨i,hFresh,hi,⟨m,hm,(le_max_left N _).trans hk,hI⟩,?_⟩
  · intro q hq
    let z := low q
    have hMem : (printedLookupVariableRestriction tag r z.1.1 z.1.2,z.2)∈bank :=
      List.mem_map_of_mem (List.mem_map_of_mem hq)
    have hScore' := hScore _ hMem
    rw [printedLookupVariableRestriction_eval] at hScore'
    change (Eq.mp (congrArg Shape.Entry h) (C r i) : ℕ→Bool) q.1=q.2
    rw [printedConcreteMasterCorpus_succ_read S hc tag E Q T r s hs hlt p h x i q.1]
    unfold printedCorpusSuccessorBit
    dsimp only
    rw [hB]
    exact hScore'

/-- Paired common successor donation when there is no upper
coordinate in the finite experiment. In particular this works at
the actual final successor rank without adding a dummy rank. -/
theorem printedActualCorpus_paired_common_terminal_successor_donor
    {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (parts : ℕ→Set ℕ) (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈parts i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (hT : ∀ r ℓ (R S : PrintedRestrictionCode), R≠S →
      ∃ n, A (printedLookupKey tag r (n::ℓ) R)≠A (printedLookupKey tag r (n::ℓ) S))
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1)
    (p : Option (ParentSpec r)) (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S)) (hP : Prefix (printedDiagramSpec S) r.1 x y)
    (parents : Bool→ℕ) (part : ℕ) (low : List (ℕ×Bool)) (Fx Fy : Finset ℕ)
    (hPar : let D := printedDiagramSpec S
      let T := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
      let C := printedConcreteMasterCorpus S hc tag E Q T
      ∀ q, p=some q → vertexEq D (C x) (C y) q.rank.1 (parents false) (parents true))
    (hCommon : ∀ q∈low, ∀ e∈(renderedPrintedOutput S hc E x s q.1).word,
      e∈PrintedSharedNamesLeft (printedDiagramSpec S) x y s)
    (hLow : (low.map Prod.fst).Nodup) :
    let D := printedDiagramSpec S
    let T := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
    let C := printedConcreteMasterCorpus S hc tag E Q T
    ∃ i∉Fx, ∃ j∉Fy,
      printedHasParent (D:=D) p (parents false) i ∧ printedHasParent (D:=D) p (parents true) j ∧
      vertexEq D (C x) (C y) r i j ∧
      (∀ q∈low, (Eq.mp (congrArg Shape.Entry h) (C x r i) : ℕ→Bool) q.1=q.2) := by
  let D := printedDiagramSpec S
  let T := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
  let C := printedConcreteMasterCorpus S hc tag E Q T
  let mark : printedAllowsMarker D r s := by rw [printedAllowsMarker,h]
  obtain ⟨fixed,hMarks⟩ := printedPairedOrdinary_make_marker_probe S hc E r s x y mark
    (low.map Prod.fst) (fun i hi e he=>by
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hi
      exact hCommon q hq e he)
  let Wx := printedCanonicalTestNumbers D L hc E x fixed.1.1
  let Wy := printedCanonicalTestNumbers D L hc E y fixed.1.2
  obtain ⟨hWx,hWxe⟩ := printedCanonicalTestNumbers_spec D L hc E x fixed.1.1
  obtain ⟨hWy,hWye⟩ := printedCanonicalTestNumbers_spec D L hc E y fixed.1.2
  have hBoth : List.Forall₂ (AlphabetNameEq D x y) (Wx.map (E.read r)) (Wy.map (E.read r)) :=
    printedForall₂_alphabet_rebase_words D L hc fixed.2 hWxe hWye
  let P := printedCatalogueParentData S hc E r p x (parents false)
  let read := fun i=>renderedPrintedOutput S hc E x s i
  let R := fun i => printedLiteralRestriction D r s hs hlt p h x
    (0,P.1,P.2,Wx.map (E.read r),[]) (read i).word
  have hKey : ((low.map Prod.fst).map (fun j=>((read j).label,(R j).2))).Nodup := by
    apply List.Nodup.map_on _ hLow
    intro i hi j hj hv
    have hProf : printedSuccessorWordProfile D r s hs hlt p h x (Wx.map (E.read r)) (read i).word =
        printedSuccessorWordProfile D r s hs hlt p h x (Wx.map (E.read r)) (read j).word :=
      congrArg (fun a=>a.2.2.2.1) hv
    have moved (i : ℕ) : printedSuccessorWordProfile D r s hs hlt p h x fixed.1.1 (read i).word =
        printedSuccessorWordProfile D r s hs hlt p h x (Wx.map (E.read r)) (read i).word :=
      printedSuccessorWordProfile_semantic D L hc r s hs hlt p h ((prefixEquivalence L hc D r.1).refl x)
        hWxe (List.forall₂_same.mpr (fun e _=>alphabetNameEq_refl D L hc x e))
    have out := printedMarkerProbes_determine_ordered_lower_word D L hc r s hs hlt p h x fixed.1.1
      (read i).word (read j).word mark (fun e he=>(List.mem_append.mp he).elim (hMarks i hi e) (hMarks j hj e))
      ((moved i).trans (hProf.trans (moved j).symm))
    exact printedRenderedOutput_identifies_slot S hc E s x i j (congrArg Prod.fst hv) out
  let Y := Fy.image (fun i=>(printedNumberedBodyAt S hc E r s y i).1)
  obtain ⟨i,hi,hip,⟨m,_,hBig,hI⟩,hScore⟩ :=
    printedActualCorpus_terminal_successor_trial_above_register S hc tag E Q parts A hA r s hs hlt p h
      x (parents false) part (Y.sup id+1) Wx hWx low Fx (by simpa only [List.map_map,Function.comp_def] using hKey)
  have hBy : LegalNumberedSuccessorBody D L hc s r (E.read s) (E.read r) y (m,Wy,[]) := by
    exact ⟨List.nodup_nil,by simp [numberedLowerNames],by simpa [numberedUpperNames] using hWy⟩
  obtain ⟨j,hjp,hJ⟩ := printedNumberedBody_at_fixed_parent S hc E r s hs hlt p h y (parents true) _ hBy
  have hj : j∉Fy := by
    intro hf
    have e : (printedNumberedBodyAt S hc E r s y j).1 = m := congrArg Prod.fst hJ
    have hm : m∈Y := by
      rw [←e]
      exact Finset.mem_image_of_mem _ hf
    exact (not_le_of_gt (Nat.lt_add_one _)) (hBig.trans (Finset.le_sup (f:=id) hm))
  have hRead (q : Rank a) (hq : q.1<r.1) := (printedCorpusRankInterface_of_trials
    S hc tag E Q T hT q x y (fun b hb=>hP b (hb.trans hq))).readback
  have hParent := printedCatalogueParentData_semantic S hc E r p x y (parents false) (parents true)
    (fun q hq=>hRead q.rank.1 q.rank.2 (parents false) (parents true) (hPar q hq))
  have hWZ : PrintedNumberedBodiesCorrespond D E x y r s
      (printedNumberedBodyAt S hc E r s x i) (printedNumberedBodyAt S hc E r s y j) := by
    rw [hI,hJ]
    exact ⟨rfl,List.forall₂_map_left_iff.mp (List.forall₂_map_right_iff.mp hBoth),.nil⟩
  have hB := printedNumberedBodies_correspond_literal S hc E r s p x y (parents false) (parents true)
    i j hip hjp hParent hWZ
  have hP₀ : parentEq (fun q : Before r=>vertexEq D (C x) (C y) q.1) p i j := by
    cases p with
    | none => trivial
    | some q =>
      change q.parent i=parents false at hip
      change q.parent j=parents true at hjp
      change vertexEq D (C x) (C y) q.rank.1 (q.parent i) (q.parent j)
      rw [hip,hjp]
      exact hPar q rfl
  have hPrior := (printedConcreteMasterCorpus_prefix_iff S hc tag E Q T hT r.1 x y).mpr hP
  exact ⟨i,hi,j,hj,hip,hjp,printedConcreteMasterCorpus_successor_reverse S hc tag E Q T r s hs hlt p h
    x y i j hP (hPrior s hlt) (hRead s hlt) hP₀ hB,hScore⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedActualCorpus_paired_common_terminal_successor_donor
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000

theorem printedTerminal_prepare_seeded_lower {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (s r : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1)
    (p : Option (ParentSpec r)) (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x : Diagram (printedDiagramSpec S)) (parent : ℕ)
    (seed : List (PrintedAlphabetName (printedDiagramSpec S) r)) (low : List ℕ) (hLow : low.Nodup) :
    let D := printedDiagramSpec S
    let P := printedCatalogueParentData S hc E r p x parent
    ∃ W : List ℕ, (∀ j∈W, firstAlphabetOccurrence D L hc (E.read r) x j=j) ∧
      (∀ d∈seed,∃ e∈W.map (E.read r),AlphabetNameEq D x x d e) ∧
      (low.map (fun i =>
        let A := renderedPrintedOutput S hc E x s i
        (A.label,(printedLiteralRestriction D r s hs hlt p h x (0,P.1,P.2,W.map (E.read r),[]) A.word).2))).Nodup := by
  let D := printedDiagramSpec S
  let P := printedCatalogueParentData S hc E r p x parent
  let mark : printedAllowsMarker D r s := by rw [printedAllowsMarker,h]
  let lower := fun i=>renderedPrintedOutput S hc E x s i
  let probe : List (PrintedAlphabetName D r) := seed++low.flatMap (fun i=>(lower i).word.map (fun e=>PrintedAlphabetName.marker mark e))
  let exactWord := probe
  let W := printedCanonicalTestNumbers D L hc E x exactWord
  let W' := W.map (E.read r)
  obtain ⟨hW,hNames⟩ := printedCanonicalTestNumbers_spec D L hc E x exactWord
  change List.Forall₂ (AlphabetNameEq D x x) exactWord W' at hNames
  refine ⟨W,hW,?_,?_⟩
  · intro d hd
    exact printedForall₂_exists_left hNames d (List.mem_append_left _ hd)
  · refine List.Nodup.map_on ?_ hLow
    intro i hi j hj hEq
    have hLabel : (lower i).label=(lower j).label := congrArg Prod.fst hEq
    have hEq' :
        (printedLiteralRestriction D r s hs hlt p h x (0,P.1,P.2,W',[]) (lower i).word).2 =
        (printedLiteralRestriction D r s hs hlt p h x (0,P.1,P.2,W',[]) (lower j).word).2 :=
      by simpa only using (Prod.mk.inj hEq).2
    have hProf : printedSuccessorWordProfile D r s hs hlt p h x W' (lower i).word =
        printedSuccessorWordProfile D r s hs hlt p h x W' (lower j).word :=
      congrArg (fun q => q.2.2.1) hEq'
    have moved (i : ℕ) :
        printedSuccessorWordProfile D r s hs hlt p h x exactWord (lower i).word =
          printedSuccessorWordProfile D r s hs hlt p h x W' (lower i).word :=
      printedSuccessorWordProfile_semantic D L hc r s hs hlt p h ((prefixEquivalence L hc D r.1).refl x)
        hNames (List.forall₂_same.mpr (fun e _=>alphabetNameEq_refl D L hc x e))
    have marks (e : PrintedAlphabetName D s) (he : e∈(lower i).word++(lower j).word) :
        (.marker mark e : PrintedAlphabetName D r)∈exactWord := by
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      rcases List.mem_append.mp he with he|he
      · exact ⟨i,hi,List.mem_map.mpr ⟨e,he,rfl⟩⟩
      · exact ⟨j,hj,List.mem_map.mpr ⟨e,he,rfl⟩⟩
    have hjoint := printedMarkerProbes_determine_ordered_lower_word D L hc r s hs hlt p h x exactWord
      (lower i).word (lower j).word mark marks ((moved i).trans (hProf.trans (moved j).symm))
    exact printedRenderedOutput_identifies_slot S hc E s x i j hLabel hjoint



def PrintedOriginalUpperTests {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (_S : PrintedSchedule L a) (r : Rank a) : Type (u+1) :=
  Option (Σ t : Rank a, PLift (r.1+1=t.1) × {R : List (ℕ×Bool) // (R.map Prod.fst).Nodup})

def PrintedOriginalUpperTests.holds {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {S : PrintedSchedule L a} {r : Rank a} (H : PrintedOriginalUpperTests S r)
    (z : Diagram (printedDiagramSpec S)) (i : ℕ) : Prop :=
  match H with
  | none => True
  | some ⟨t,⟨⟨ht⟩,vals⟩⟩ =>
    let h := shape_at_successor ht ((printedDiagramSpec S).shape t)
    ∀ v∈vals.1,(Eq.mp (congrArg Shape.Entry h.choose_spec.choose_spec) (z t v.1) : ℕ→Bool) i=v.2

theorem chosenUpperTests_holds {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {S : PrintedSchedule L a} {r t : Rank a} (h : r.1+1=t.1) (hlt : r.1<t.1)
    (p : Option (ParentSpec t)) (hs : (printedDiagramSpec S).shape t=.successor ⟨r,hlt⟩ h p)
    (u : {R : List (ℕ×Bool) // (R.map Prod.fst).Nodup})
    (z : Diagram (printedDiagramSpec S)) (i : ℕ) :
    PrintedOriginalUpperTests.holds (S:=S) (some ⟨t,⟨⟨h⟩,u⟩⟩) z i ↔
      ∀ v∈u.1,(Eq.mp (congrArg Shape.Entry hs) (z t v.1) : ℕ→Bool) i=v.2 := by
  have HH := shape_at_successor h ((printedDiagramSpec S).shape t)
  have ee : HH.choose=p := congrArg parentSpec (HH.choose_spec.choose_spec.symm.trans hs)
  unfold PrintedOriginalUpperTests.holds
  change (∀ v∈u.1,(Eq.mp (congrArg Shape.Entry HH.choose_spec.choose_spec) (z t v.1) : ℕ→Bool) i=v.2) ↔ _
  subst p
  rfl

private theorem member_of_seededWord {a : Ordinal.{u}}
    (D : DiagramSpec a) (L₀ : LadderSystem.{u}) (hc : Countable (Rank a))
    {x y : Diagram D} {r : Rank a} {e f : PrintedAlphabetName D r}
    (he : e∉PrintedSharedNamesLeft D x y r) (hf : AlphabetNameEq D x x e f) :
    f∉PrintedSharedNamesLeft D x y r := by
  rintro ⟨g,hg⟩
  exact he ⟨g,alphabetNameEq_trans D L₀ hc hf hg⟩

theorem printedActualCorpus_private_split_successor_raw {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (parts : ℕ→Set ℕ) (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p → ∃ n∈parts i, k≤n ∧ ∀ t∈p,A (printedTrialEval n t.1)=t.2)
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1)
    (p : Option (ParentSpec r)) (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S)) (d : PrintedAlphabetName (printedDiagramSpec S) r)
    (hd : d∉PrintedSharedNamesLeft (printedDiagramSpec S) x y r)
    (parent part : ℕ) (lo : List (ℕ×Bool)) (hLo : (lo.map Prod.fst).Nodup)
    (high : PrintedOriginalUpperTests S r) (F : Finset ℕ) :
    let D := printedDiagramSpec S
    let C := printedConcreteMasterCorpus S hc tag E Q (fun r ℓ B=>A (printedLookupKey tag r ℓ B)) x
    ∃ i∉F, printedHasParent (D:=D) p parent i ∧
      (∃ f∈(renderedPrintedOutput S hc E x r i).word,f∉PrintedSharedNamesLeft D x y r) ∧
      (∀ u∈lo,(Eq.mp (congrArg Shape.Entry h) (C r i) : ℕ→Bool) u.1=u.2) ∧ high.holds C i := by
  let D := printedDiagramSpec S
  have seed (W : List ℕ) (i m : ℕ) (hf : ∃ e∈W.map (E.read r),AlphabetNameEq D x x d e)
      (hp : printedHasParent (D:=D) p parent i) (hBody : printedNumberedBodyAt S hc E r s x i=(m,W,[])) :
      ∃ f∈(renderedPrintedOutput S hc E x r i).word,f∉PrintedSharedNamesLeft D x y r := by
    obtain ⟨f,hF,hEq⟩ := hf
    have hr := (printedCatalogueSuccessor_body_render S hc E r s hs hlt p h x parent i m W hp hBody).2.2
    exact ⟨f,hr ▸ List.mem_append_right _ hF,member_of_seededWord D L hc hd hEq⟩
  change ∃ i∉F, printedHasParent (D:=D) p parent i ∧ _
  cases high with
  | none =>
    obtain ⟨W,hW,hSeed,hKey⟩ := printedTerminal_prepare_seeded_lower S hc E s r hs hlt p h x parent [d]
      (lo.map Prod.fst) hLo
    obtain ⟨i,hi,hp,⟨m,_,_,hB⟩,hRead⟩ := printedActualCorpus_terminal_successor_trial_above_register
      S hc tag E Q parts A hA r s hs hlt p h x parent part 0 W hW lo F
      (by simpa only [List.map_map,Function.comp_def] using hKey)
    exact ⟨i,hi,hp,seed W i m (hSeed d (by simp)) hp hB,hRead,trivial⟩
  | some v =>
    obtain ⟨t,⟨⟨ht⟩,up⟩⟩ := v
    obtain ⟨p',hlt',h'⟩ := shape_at_successor ht (D.shape t)
    obtain ⟨W,hW,hSeed,hKey,hHigh⟩ := printedOrdinaryTrial_prepare_seeded_ports S hc E s r t hs hlt p h
      ht hlt' p' h' x parent [d] (lo.map Prod.fst) (up.1.map Prod.fst) hLo up.2
    obtain ⟨i,hi,hp,⟨m,_,hB⟩,hRead,hUp⟩ := printedActualCorpus_ordinary_successor_trial
      S hc tag E Q parts A hA r s t hs hlt p h ht hlt' p' h' x parent part W hW lo up.1 F
      ⟨by simpa only [List.map_map,Function.comp_def] using hKey,
        by simpa only [List.map_map,Function.comp_def] using hHigh⟩
    exact ⟨i,hi,hp,seed W i m (hSeed d (by simp)) hp hB,hRead,(chosenUpperTests_holds ht hlt' p' h' up _ _).mpr hUp⟩

theorem printedActualCorpus_private_split_bottom_raw {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (parts : ℕ→Set ℕ) (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p → ∃ n∈parts i, k≤n ∧ ∀ t∈p,A (printedTrialEval n t.1)=t.2)
    (r : Rank a) (hr : r.1=0) (h : (printedDiagramSpec S).shape r=.base hr)
    (x y : Diagram (printedDiagramSpec S)) (d : PrintedAlphabetName (printedDiagramSpec S) r)
    (hd : d∉PrintedSharedNamesLeft (printedDiagramSpec S) x y r)
    (part : ℕ) (O : Set PrintedCantor) (hO : ∀ m∈parts part,∀ n z,Q.encode m n z∈O)
    (high : PrintedOriginalUpperTests S r) (F : Finset ℕ) :
    let D := printedDiagramSpec S
    let C := printedConcreteMasterCorpus S hc tag E Q (fun r ℓ B=>A (printedLookupKey tag r ℓ B)) x
    ∃ i∉F, Eq.mp (congrArg Shape.Entry h) (C r i)∈O ∧
      (∃ f∈(renderedPrintedOutput S hc E x r i).word,f∉PrintedSharedNamesLeft D x y r) ∧ high.holds C i := by
  let D := printedDiagramSpec S
  have seed (W : List ℕ) (i m : ℕ) (hf : ∃ e∈W.map (E.read r),AlphabetNameEq D x x d e)
      (hBody : printedWordBodyRoster D L hc (E.read r) Unit x i=((),m,W)) :
      ∃ f∈(renderedPrintedOutput S hc E x r i).word,f∉PrintedSharedNamesLeft D x y r := by
    obtain ⟨f,hF,hEq⟩ := hf
    refine ⟨f,?_,member_of_seededWord D L hc hd hEq⟩
    rw [renderedPrintedOutput_base_data S hc E r hr h x i,hBody]
    exact hF
  have nonempty (W : List ℕ) (hf : ∃ e∈W.map (E.read r),AlphabetNameEq D x x d e) : W≠[] := by
    rintro rfl
    obtain ⟨f,hf,_⟩ := hf
    exact List.not_mem_nil hf
  cases high with
  | none =>
    let W := printedCanonicalTestNumbers D L hc E x [d]
    obtain ⟨hW,hSem⟩ := printedCanonicalTestNumbers_spec D L hc E x [d]
    have hf : ∃ e∈W.map (E.read r),AlphabetNameEq D x x d e :=
      printedForall₂_exists_left hSem d (by simp)
    obtain ⟨i,hi,⟨m,_,hBody⟩,hB,_⟩ := printedActualCorpus_terminal_bottom_seeded_donor
      S hc tag E Q parts A hA r hr h x part O W hW (nonempty W hf) hO F
    exact ⟨i,hi,hB,seed W i m hf hBody,trivial⟩
  | some v =>
    obtain ⟨t,⟨⟨ht⟩,up⟩⟩ := v
    obtain ⟨p',hlt',h'⟩ := shape_at_successor ht (D.shape t)
    obtain ⟨W,hW,hSeed,hKey⟩ := printedUpperPorts_prepare_seeded_after_prefix S hc E r t ht hlt' p' h' x
      [] [d] (up.1.map Prod.fst) up.2
    have hf := hSeed d (by simp)
    obtain ⟨i,hi,⟨m,_,hB⟩,hRead,_,hUp⟩ := printedActualCorpus_ordinary_bottom_trial
      S hc tag E Q parts A hA r hr h t ht hlt' p' h' x part W hW (nonempty W hf) O
      (fun m hm z=>hO m hm _ z) up.1 F
      (by simpa only [List.nil_append,List.map_map,Function.comp_def] using hKey)
    exact ⟨i,hi,hRead,seed W i m hf hB,(chosenUpperTests_holds ht hlt' p' h' up _ _).mpr hUp⟩

theorem printedActualCorpus_private_split_limit_raw {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (parts : ℕ→Set ℕ) (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p → ∃ n∈parts i, k≤n ∧ ∀ t∈p,A (printedTrialEval n t.1)=t.2)
    (r : Rank a) (hr : IsSuccLimit r.1)
    (x y : Diagram (printedDiagramSpec S)) (d : PrintedAlphabetName (printedDiagramSpec S) r)
    (hd : d∉PrintedSharedNamesLeft (printedDiagramSpec S) x y r) (part : ℕ) (old : List ℕ)
    (high : PrintedOriginalUpperTests S r) (F : Finset ℕ) :
    let D := printedDiagramSpec S
    let C := printedConcreteMasterCorpus S hc tag E Q (fun r ℓ B=>A (printedLookupKey tag r ℓ B)) x
    ∃ i∉F, (∀ n (hn : n<old.length),
      (Eq.mp (congrArg Shape.Entry (scheduleShape_limit S r hr)) (C r i) : ℕ→ℕ) n=old[n]'hn) ∧
      (∃ f∈(renderedPrintedOutput S hc E x r i).word,f∉PrintedSharedNamesLeft D x y r) ∧ high.holds C i := by
  let D := printedDiagramSpec S
  let f := printedWordBodyRoster D L hc (E.read r) (List ℕ) x
  have seed (W : List ℕ) (i m : ℕ) (hf : ∃ e∈W.map (E.read r),AlphabetNameEq D x x d e)
      (hB : f i=(old,m,W)) :
      ∃ f∈(renderedPrintedOutput S hc E x r i).word,f∉PrintedSharedNamesLeft D x y r := by
    obtain ⟨e,hE,hEq⟩ := hf
    refine ⟨e,?_,member_of_seededWord D L hc hd hEq⟩
    rw [renderedPrintedOutput_limit_data S hc E r hr x i]
    change e∈(renderPrintedLimit E (f i) _ _).word
    unfold renderPrintedLimit
    exact List.mem_append_right _ (hB.symm ▸ hE)
  cases high with
  | none =>
    let W := printedCanonicalTestNumbers D L hc E x [d]
    obtain ⟨hW,hSem⟩ := printedCanonicalTestNumbers_spec D L hc E x [d]
    have hf : ∃ e∈W.map (E.read r),AlphabetNameEq D x x d e :=
      printedForall₂_exists_left hSem d (by simp)
    obtain ⟨i,hi,⟨m,_,hB⟩,hPath⟩ :=
      printedActualCorpus_terminal_limit_seeded_donor S hc tag E Q parts A hA r hr x part old W hW F
    exact ⟨i,hi,hPath,seed W i m hf hB,trivial⟩
  | some v =>
    obtain ⟨t,⟨⟨ht⟩,up⟩⟩ := v
    obtain ⟨p',hlt',h'⟩ := shape_at_successor ht (D.shape t)
    let V := List.ofFn (fun n : Fin old.length =>
      let s := (scheduleLadder L r hr n.1).1
      (renderedPrintedOutput S hc E x s (renderedFinitePrefixNode old n (S.words r))).word.map
        (fun e=>printedNameLift D s e r (scheduleLadder L r hr n.1).2.le))
    obtain ⟨W,hW,hSeed,hKey⟩ := printedUpperPorts_prepare_seeded_after_prefix S hc E r t ht hlt' p' h' x
      V.flatten [d] (up.1.map Prod.fst) up.2
    obtain ⟨i,hi,⟨m,_,hB⟩,hPath,hUp⟩ := printedActualCorpus_ordinary_limit_trial
      S hc tag E Q parts A hA r hr t ht hlt' p' h' x part old W hW up.1 F
      (by simpa only [List.map_map,Function.comp_def] using hKey)
    exact ⟨i,hi,hPath,seed W i m (hSeed d (by simp)) hB,(chosenUpperTests_holds ht hlt' p' h' up _ _).mpr hUp⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedActualCorpus_private_split_successor_raw
#print axioms InvariantsUniversality.Chapter4.Interval.printedActualCorpus_private_split_bottom_raw
#print axioms InvariantsUniversality.Chapter4.Interval.printedActualCorpus_private_split_limit_raw
