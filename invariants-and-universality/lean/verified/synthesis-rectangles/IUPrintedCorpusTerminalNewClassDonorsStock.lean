import IUPrintedCorpusNewClassDonorsStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 3600000

def printedRetunedTerminalClassBank {L : LadderSystem.{u}} {a : Ordinal.{u}} (S : PrintedSchedule L a)
    (hc : Countable (Rank a)) (tag : Rank a↪ℕ) (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x : Diagram (printedDiagramSpec S)) (parent : ℕ) (B : NumberedSuccessorBody)
    (lower : List (ℕ×Bool)) : PrintedTrialPattern :=
  let D := printedDiagramSpec S
  let P := printedCatalogueParentData S hc E r p x parent
  let fields := printedRetunedBodyFields E r s P B 0
  lower.map (fun q => let v := renderedPrintedOutput S hc E x s q.1
    (printedLookupVariableRestriction tag r v.label
      (printedLiteralRestriction D r s hs hlt p h x fields v.word),q.2))

theorem printedRetunedTerminalClassBank_legal {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x : Diagram (printedDiagramSpec S)) (parent : ℕ) (B : NumberedSuccessorBody)
    (lower : List (ℕ×Bool))
    (hKey : let D := printedDiagramSpec S
      let P := printedCatalogueParentData S hc E r p x parent
      let F := printedRetunedBodyFields E r s P B 0
      (lower.map (fun j=>let v := renderedPrintedOutput S hc E x s j.1
        (v.label,(printedLiteralRestriction D r s hs hlt p h x F v.word).2))).Nodup) :
    PrintedTrialLegal (printedRetunedTerminalClassBank S hc tag E r s hs hlt p h x parent B lower) := by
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
    simpa only [printedRetunedTerminalClassBank,List.map_map,Function.comp_def,
      printedLookupVariableRestriction_eval] using hN

theorem printedActualCorpus_terminal_retuned_class_at_register {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (A : List ℕ→Bool)
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x : Diagram (printedDiagramSpec S)) (parent n : ℕ) (B : NumberedSuccessorBody)
    (hB : LegalNumberedSuccessorBody (printedDiagramSpec S) L hc s r (E.read s) (E.read r) x B)
    (lower : List (ℕ×Bool)) (Used : Finset ℕ)
    (hFresh : ∀ i∈Used,(printedNumberedBodyAt S hc E r s x i).1<n)
    (hTest : ∀ q∈printedRetunedTerminalClassBank S hc tag E r s hs hlt p h x parent B lower,
      A (printedTrialEval n q.1)=q.2) :
    let D := printedDiagramSpec S
    let T := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
    let C := printedConcreteMasterCorpus S hc tag E Q T x
    ∃ i∉Used, printedHasParent (D:=D) p parent i ∧ printedNumberedBodyAt S hc E r s x i=(n,B.2) ∧
      (∀ q∈lower, (Eq.mp (congrArg Shape.Entry h) (C r i) : ℕ→Bool) q.1=q.2) := by
  let D := printedDiagramSpec S
  let T := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
  let C := printedConcreteMasterCorpus S hc tag E Q T x
  let P := printedCatalogueParentData S hc E r p x parent
  let fs := printedRetunedBodyFields E r s P B 0
  let low := fun q : ℕ×Bool => let v := renderedPrintedOutput S hc E x s q.1
    ((v.label,printedLiteralRestriction D r s hs hlt p h x fs v.word),q.2)

  obtain ⟨i,hi,hBody⟩ := printedNumberedBody_at_fixed_parent S hc E r s hs hlt p h x parent (n,B.2) hB
  have unused : i∉Used := by
    intro hi
    have hRaw := hFresh i hi
    rw [hBody] at hRaw
    exact (lt_irrefl _) hRaw
  have hFields : printedLiteralSuccessorFields_at S hc E r s p x i=printedRetunedBodyFields E r s P B n := by
    rw [printedLiteralSuccessorFields_at_with_parent S hc E r s p x parent i hi,hBody]
    rfl
  refine ⟨i,unused,hi,hBody,?_⟩
  · intro q hq
    let u := low q
    have hK : (printedLookupVariableRestriction tag r u.1.1 u.1.2,u.2)∈
        printedRetunedTerminalClassBank S hc tag E r s hs hlt p h x parent B lower :=
      List.mem_map_of_mem hq
    have he := hTest _ hK
    rw [printedLookupVariableRestriction_eval] at he
    change (Eq.mp (congrArg Shape.Entry h) (C r i) : ℕ→Bool) q.1=q.2
    rw [printedConcreteMasterCorpus_succ_read S hc tag E Q T r s hs hlt p h x i q.1]
    unfold printedCorpusSuccessorBit
    dsimp only
    rw [hFields]
    exact he

theorem printedRetunedTerminalClassBank_prepare_append {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x : Diagram (printedDiagramSpec S)) (parent : ℕ) (B : NumberedSuccessorBody)
    (H : Set (PrintedAlphabetName (printedDiagramSpec S) r))
    (hH : ∀ {u v}, AlphabetNameEq (printedDiagramSpec S) x x u v → v∈H → u∈H)
    (lower : List (ℕ×Bool)) (hLo : (lower.map Prod.fst).Nodup)
    (hMark : let mark : printedAllowsMarker (printedDiagramSpec S) r s := by rw [printedAllowsMarker,h]
      ∀ q∈lower, ∀ e∈(renderedPrintedOutput S hc E x s q.1).word,
        PrintedAlphabetName.marker mark e∈H) :
    let D := printedDiagramSpec S
    ∃ W : List ℕ, (∀ j∈W, firstAlphabetOccurrence D L hc (E.read r) x j=j ∧ E.read r j∈H) ∧
      PrintedTrialLegal (printedRetunedTerminalClassBank S hc tag E r s hs hlt p h
        x parent (B.1,B.2.1++W,B.2.2) lower) := by
  let D := printedDiagramSpec S
  let P := printedCatalogueParentData S hc E r p x parent
  let mark : printedAllowsMarker D r s := by rw [printedAllowsMarker,h]
  let lowerWord := fun q : ℕ => (renderedPrintedOutput S hc E x s q).word
  let markers : List (PrintedAlphabetName D r) :=
    lower.flatMap (fun q=>(lowerWord q.1).map (PrintedAlphabetName.marker mark))
  let target := markers
  let W := printedCanonicalTestNumbers D L hc E x target
  let actual := W.map (E.read r)
  obtain ⟨hNorm,hNames⟩ := printedCanonicalTestNumbers_spec D L hc E x target
  change List.Forall₂ (AlphabetNameEq D x x) target actual at hNames
  have htarg (u : PrintedAlphabetName D r) (hu : u∈target) : u∈H := by
    obtain ⟨q,hq,he⟩ := List.mem_flatMap.mp hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
    exact hMark q hq v hv
  refine ⟨W,fun n hn=>⟨hNorm n hn,?_⟩,?_⟩
  · have hu : E.read r n∈actual := List.mem_map_of_mem hn
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hu
    have k : j<target.length := hNames.length_eq ▸ hj
    have hn := hNames.get k hj
    have hv : AlphabetNameEq D x x target[j] (E.read r n) := he ▸ hn
    exact hH (alphabetNameEq_symm D L hc hv) (htarg _ (List.getElem_mem k))
  let C : NumberedSuccessorBody := (B.1,B.2.1++W,B.2.2)
  let Fx := printedRetunedBodyFields E r s P C 0
  apply printedRetunedTerminalClassBank_legal
  have HH : ((lower.map Prod.fst).map (fun i=> let v := renderedPrintedOutput S hc E x s i
    (v.label,(printedLiteralRestriction D r s hs hlt p h x Fx v.word).2))).Nodup := by
    refine List.Nodup.map_on ?_ hLo
    intro i hi j hj he
    have hLab := (Prod.mk.inj he).1
    have hp := congrArg (fun R : List ℕ × PrintedLetterVector × PrintedLetterVector ×
      List (List ℕ × ℕ × PrintedLetterVector)=>R.2.2.1) (Prod.mk.inj he).2
    change printedSuccessorWordProfile D r s hs hlt p h x ((B.2.1++W).map (E.read r)) (lowerWord i)=
      printedSuccessorWordProfile D r s hs hlt p h x ((B.2.1++W).map (E.read r)) (lowerWord j) at hp
    rw [List.map_append] at hp
    change printedSuccessorWordProfile D r s hs hlt p h x ((B.2.1.map (E.read r))++actual) (lowerWord i)=
      printedSuccessorWordProfile D r s hs hlt p h x ((B.2.1.map (E.read r))++actual) (lowerWord j) at hp
    have eqn (i : ℕ) : printedSuccessorWordProfile D r s hs hlt p h x ((B.2.1.map (E.read r))++actual) (lowerWord i)=
      printedSuccessorWordProfile D r s hs hlt p h x (B.2.1.map (E.read r)) (lowerWord i) ++
      printedSuccessorWordProfile D r s hs hlt p h x actual (lowerWord i) := List.map_append
    rw [eqn i,eqn j] at hp
    have hp' := congrArg (List.drop (B.2.1.length)) hp
    have hLen (i : ℕ) : (printedSuccessorWordProfile D r s hs hlt p h x (B.2.1.map (E.read r)) (lowerWord i)).length = B.2.1.length := by
      simp [printedSuccessorWordProfile]
    rw [←hLen i,List.drop_left,hLen i,←hLen j,List.drop_left] at hp'
    have move (i : ℕ) :
        printedSuccessorWordProfile D r s hs hlt p h x target (lowerWord i)=
          printedSuccessorWordProfile D r s hs hlt p h x actual (lowerWord i) :=
      printedSuccessorWordProfile_semantic D L hc r s hs hlt p h ((prefixEquivalence L hc D r.1).refl x)
        hNames (List.forall₂_same.mpr (fun e _=>alphabetNameEq_refl D L hc x e))
    have markAt (k : ℕ) (hk : k∈lower.map Prod.fst)
        (e : PrintedAlphabetName D s) (he : e∈lowerWord k) : PrintedAlphabetName.marker mark e∈target := by
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hk
      exact List.mem_flatMap.mpr ⟨q,hq,List.mem_map_of_mem he⟩
    have hWord := printedMarkerProbes_determine_ordered_lower_word D L hc r s hs hlt p h x target
      (lowerWord i) (lowerWord j) mark
        (fun e he=>(List.mem_append.mp he).elim (markAt i hi e) (markAt j hj e))
        ((move i).trans (hp'.trans (move j).symm))
    exact printedRenderedOutput_identifies_slot S hc E s x i j hLab hWord
  simpa only [List.map_map,Function.comp_def] using HH

theorem printedActualCorpus_terminal_new_first_class_donor {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (parts : ℕ→Set ℕ) (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈parts i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1)
    (p : Option (ParentSpec r)) (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S)) (parent other i₀ part : ℕ)
    (hPar : printedHasParent (D:=printedDiagramSpec S) p parent i₀)
    (hPair : PrintedPairedCatalogueParent S hc E r s hs hlt p h x y parent other)
    (both : Bool)
    (hKind : let D := printedDiagramSpec S
      (∃ j, printedHasParent (D:=D) p other j ∧
       printedSharedClassKeyLeft S hc E r s hs hlt p h x y i₀ =
         printedSharedClassKeyRight S hc E r s hs hlt p h x y j) ↔ both=true)
    (lower : List (ℕ×Bool)) (Used : Finset ℕ)
    (hLo : (lower.map Prod.fst).Nodup)
    (hCommon : ∀ q∈lower, ∀ e∈(renderedPrintedOutput S hc E x s q.1).word,
      e∈PrintedSharedNamesLeft (printedDiagramSpec S) x y s)
    :
    let D := printedDiagramSpec S
    let T := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
    let C := printedConcreteMasterCorpus S hc tag E Q T x
    let X := printedSharedClassKeyLeft S hc E r s hs hlt p h x y
    let Y := printedSharedClassKeyRight S hc E r s hs hlt p h x y
    ∃ i, printedHasParent (D:=D) p parent i ∧
      (∀ j∈Used,X i≠X j) ∧
      ((∃ j, printedHasParent (D:=D) p other j ∧ X i=Y j) ↔ both=true) ∧
      (∀ q∈lower, (Eq.mp (congrArg Shape.Entry h) (C r i) : ℕ→Bool) q.1=q.2) := by
  let D := printedDiagramSpec S
  let X := printedSharedClassKeyLeft S hc E r s hs hlt p h x y
  let Y := printedSharedClassKeyRight S hc E r s hs hlt p h x y
  let H : Set (PrintedAlphabetName D r) := if both then PrintedNextSharedNamesLeft D r s hs hlt p h x y else univ
  have hH {u v : PrintedAlphabetName D r} (he : AlphabetNameEq D x x u v) (hv : v∈H) : u∈H := by
    cases both
    · exact mem_univ _
    · exact printedNextSharedNamesLeft_semantic D L hc r s hs hlt p h x y he hv
  have hMark (q : ℕ×Bool) (hq : q∈lower) (e : PrintedAlphabetName D s)
      (he : e∈(renderedPrintedOutput S hc E x s q.1).word) :
      PrintedAlphabetName.marker (show printedAllowsMarker D r s by rw [printedAllowsMarker,h]) e∈H := by
    cases both
    · exact mem_univ _
    · exact printedImmediateMarker_in_next_shared D L hc r s hs hlt p h x y e (hCommon q hq e he)
  let B := printedNumberedBodyAt S hc E r s x i₀
  obtain ⟨W,hNorm,hBank⟩ := printedRetunedTerminalClassBank_prepare_append S hc tag E r s hs hlt p h
    x parent B H (fun {_ _}=>hH) lower hLo hMark
  let B' : NumberedSuccessorBody := (B.1,B.2.1++W,B.2.2)
  have hB' : LegalNumberedSuccessorBody D L hc s r (E.read s) (E.read r) x B' :=
    printedLegalSuccessorBody_append_main D L hc E r s x B W
      (printedNumberedBodyAt_legal S hc E r s x i₀) (fun j hj=>(hNorm j hj).1)
  obtain ⟨i',hi',hB,hImp,hFor⟩ := printedSharedClass_append_actual_main_incidence S hc E r s hs hlt p h
    x y i₀ parent other hPar W (fun j hj=>(hNorm j hj).1)
  have hKind' : (∃ j, printedHasParent (D:=D) p other j ∧ X i'=Y j) ↔ both=true := by
    refine ⟨fun he=>hKind.mp (hImp he),fun hb=>?_⟩
    have hS : ∀ i∈W, E.read r i∈PrintedNextSharedNamesLeft D r s hs hlt p h x y :=
      fun i hi=>by simpa [H,hb] using (hNorm i hi).2
    obtain ⟨V,hV,hWV⟩ := printedNextShared_actual_normalized_mate_word S hc E r s hs hlt p h x y W hS
    exact hFor V hV hWV (hKind.mpr hb)
  let U := Used.image (fun j=>(printedNumberedBodyAt S hc E r s x j).1)
  let bank := printedRetunedTerminalClassBank S hc tag E r s hs hlt p h x parent B' lower
  obtain ⟨n,_,hn,hN⟩ := hA part bank (U.sup id+1) hBank
  have fresh (j : ℕ) (hj : j∈Used) : (printedNumberedBodyAt S hc E r s x j).1<n :=
    Nat.lt_of_succ_le ((Nat.succ_le_succ (Finset.le_sup (f:=id) (Finset.mem_image_of_mem _ hj))).trans hn)
  obtain ⟨i,_,hi,hI,hReadL⟩ := printedActualCorpus_terminal_retuned_class_at_register S hc tag E Q A
    r s hs hlt p h x parent n B' hB' lower Used fresh hN
  obtain ⟨i'',hi'',hI'',hEq⟩ := printedSharedClass_retune_same_incidence S hc E r s hs hlt p h x y
    i' parent other parent other n hi' hPair hPair
  have hKey : X i=X i'' := by
    apply funext
    intro Z
    unfold X printedSharedClassKeyLeft
    rw [printedLiteralSuccessorFields_at_with_parent S hc E r s p x parent i hi,
        printedLiteralSuccessorFields_at_with_parent S hc E r s p x parent i'' hi'',hI,hI'',hB]
  refine ⟨i,hi,?_,?_ ,hReadL⟩
  · intro j hj he
    have hm := printedSharedClassKeyLeft_recovers_m S hc E r s hs hlt p h x y i j he
    rw [hI] at hm
    exact (not_le_of_gt (fresh j hj)) hm.le
  · change (∃ j, printedHasParent (D:=D) p other j ∧ X i=Y j) ↔ both=true
    change (∃ j, printedHasParent (D:=D) p other j ∧ X i'=Y j) ↔
      (∃ j, printedHasParent (D:=D) p other j ∧ X i''=Y j) at hEq
    rw [hKey,←hEq]
    exact hKind'


theorem printedActualCorpus_terminal_new_extra_class_donor {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (parts : ℕ→Set ℕ) (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈parts i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1)
    (p : Option (ParentSpec r)) (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x : Diagram (printedDiagramSpec S)) (parent part : ℕ)
    (H : Set (PrintedAlphabetName (printedDiagramSpec S) s))
    (lower : List (ℕ×Bool)) (Used : Finset ℕ)
    (hLo : (lower.map Prod.fst).Nodup) :
    let D := printedDiagramSpec S
    let T := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
    let C := printedConcreteMasterCorpus S hc tag E Q T x
    let X := printedOneSideClassKey S hc E r s hs hlt p h x H
    ∃ i, printedHasParent (D:=D) p parent i ∧ (∀ j∈Used,X i≠X j) ∧
      ∀ q∈lower, (Eq.mp (congrArg Shape.Entry h) (C r i) : ℕ→Bool) q.1=q.2 := by
  let D := printedDiagramSpec S
  let X := printedOneSideClassKey S hc E r s hs hlt p h x H
  let B : NumberedSuccessorBody := (0,[],[])
  obtain ⟨W,hW,hBank⟩ := printedRetunedTerminalClassBank_prepare_append S hc tag E r s hs hlt p h
    x parent B univ (fun {_ _} _ _ => mem_univ _) lower hLo (fun _ _ _ _=>mem_univ _)
  let B' : NumberedSuccessorBody := (0,W,[])
  have hB : LegalNumberedSuccessorBody D L hc s r (E.read s) (E.read r) x B' := by
    simpa [B',LegalNumberedSuccessorBody,numberedLowerNames,numberedUpperNames] using fun j hj=>(hW j hj).1
  have hBank : PrintedTrialLegal (printedRetunedTerminalClassBank S hc tag E r s hs hlt p h
    x parent B' lower) := by
    simpa [B,B'] using hBank
  let U := Used.image (fun j=>(printedNumberedBodyAt S hc E r s x j).1)
  let bank := printedRetunedTerminalClassBank S hc tag E r s hs hlt p h x parent B' lower
  obtain ⟨n,_,hn,hN⟩ := hA part bank (U.sup id+1) hBank
  have fresh (j : ℕ) (hj : j∈Used) : (printedNumberedBodyAt S hc E r s x j).1<n :=
    Nat.lt_of_succ_le ((Nat.succ_le_succ (Finset.le_sup (f:=id) (Finset.mem_image_of_mem _ hj))).trans hn)
  obtain ⟨i,_,hi,hI,hRead⟩ := printedActualCorpus_terminal_retuned_class_at_register S hc tag E Q A
    r s hs hlt p h x parent n B' hB lower Used fresh hN
  refine ⟨i,hi,?_,hRead⟩
  intro j hj hEq
  have hm := printedOneSideClassKey_recovers_m S hc E r s hs hlt p h x H i j hEq
  rw [hI] at hm
  exact (not_le_of_gt (fresh j hj)) hm.le


end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedActualCorpus_terminal_new_first_class_donor
#print axioms InvariantsUniversality.Chapter4.Interval.printedActualCorpus_terminal_new_extra_class_donor
