import IUPrintedCorpusHiddenClassDonorStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

def printedRetunedBodyFields {a : Ordinal.{u}} {D : DiagramSpec a}
    (E : PrintedAlphabetEnumerators D) (r s : Rank a)
    (P : List ℕ × List (PrintedAlphabetName D r)) (B : NumberedSuccessorBody) (n : ℕ) :
    PrintedLiteralSuccessorFields D r s :=
  (n,P.1,P.2,B.2.1.map (E.read r),B.2.2.map (fun q=>(E.read s q.1,q.2.1,q.2.2.map (E.read r))))

def printedRetunedBodyWord {a : Ordinal.{u}} {D : DiagramSpec a}
    (E : PrintedAlphabetEnumerators D) (r s : Rank a) (mark : printedAllowsMarker D r s)
    (P : List ℕ × List (PrintedAlphabetName D r)) (B : NumberedSuccessorBody) :
    List (PrintedAlphabetName D r) :=
  (renderPrintedSuccessor E mark B P.1 P.2).word

def printedRetunedBodyTail {a : Ordinal.{u}} {D : DiagramSpec a} {r : Rank a}
    (P : List ℕ × List (PrintedAlphabetName D r)) (B : NumberedSuccessorBody) : List ℕ :=
  [P.1.length,P.2.length,B.2.1.length,B.2.2.length]++P.1++B.2.2.flatMap (fun q=>[q.2.1,q.2.2.length])

def printedRetunedClassBank {L : LadderSystem.{u}} {a : Ordinal.{u}} (S : PrintedSchedule L a)
    (hc : Countable (Rank a)) (tag : Rank a↪ℕ) (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (r s t : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (hts : r.1+1=t.1) (htl : r.1<t.1) (p' : Option (ParentSpec t))
    (ht : (printedDiagramSpec S).shape t=.successor ⟨r,htl⟩ hts p')
    (x : Diagram (printedDiagramSpec S)) (parent : ℕ) (B : NumberedSuccessorBody)
    (lower upper : List (ℕ×Bool)) : PrintedTrialPattern :=
  let D := printedDiagramSpec S
  let P := printedCatalogueParentData S hc E r p x parent
  let mark : printedAllowsMarker D r s := by rw [printedAllowsMarker,h]
  let fields := printedRetunedBodyFields E r s P B 0
  let word := printedRetunedBodyWord E r s mark P B
  let low := lower.map (fun q => let v := renderedPrintedOutput S hc E x s q.1
    ((v.label,printedLiteralRestriction D r s hs hlt p h x fields v.word),q.2))
  let high := upper.map (fun q=> (printedLiteralRestriction D t r hts htl p' ht x
    (printedLiteralSuccessorFields_at S hc E t r p' x q.1) word,q.2))
  printedOrdinaryTrialPattern tag r t (printedRetunedBodyTail P B) low high

set_option maxHeartbeats 2000000 in
theorem printedActualCorpus_retuned_class_at_register {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (A : List ℕ→Bool)
    (r s t : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (hts : r.1+1=t.1) (htl : r.1<t.1) (p' : Option (ParentSpec t))
    (ht : (printedDiagramSpec S).shape t=.successor ⟨r,htl⟩ hts p')
    (x : Diagram (printedDiagramSpec S)) (parent n : ℕ) (B : NumberedSuccessorBody)
    (hB : LegalNumberedSuccessorBody (printedDiagramSpec S) L hc s r (E.read s) (E.read r) x B)
    (lower upper : List (ℕ×Bool)) (Used : Finset ℕ)
    (hFresh : ∀ i∈Used,(printedNumberedBodyAt S hc E r s x i).1<n)
    (hTest : ∀ q∈printedRetunedClassBank S hc tag E r s t hs hlt p h hts htl p' ht x parent B lower upper,
      A (printedTrialEval n q.1)=q.2) :
    let D := printedDiagramSpec S
    let T := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
    let C := printedConcreteMasterCorpus S hc tag E Q T x
    ∃ i∉Used, printedHasParent (D:=D) p parent i ∧ printedNumberedBodyAt S hc E r s x i=(n,B.2) ∧
      (∀ q∈lower, (Eq.mp (congrArg Shape.Entry h) (C r i) : ℕ→Bool) q.1=q.2) ∧
      (∀ q∈upper, (Eq.mp (congrArg Shape.Entry ht) (C t q.1) : ℕ→Bool) i=q.2) := by
  let D := printedDiagramSpec S
  let T := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
  let C := printedConcreteMasterCorpus S hc tag E Q T x
  let P := printedCatalogueParentData S hc E r p x parent
  let mark : printedAllowsMarker D r s := by rw [printedAllowsMarker,h]
  let fs := printedRetunedBodyFields E r s P B 0
  let w := printedRetunedBodyWord E r s mark P B
  let low := fun q : ℕ×Bool => let v := renderedPrintedOutput S hc E x s q.1
    ((v.label,printedLiteralRestriction D r s hs hlt p h x fs v.word),q.2)
  let high := fun q : ℕ×Bool => (printedLiteralRestriction D t r hts htl p' ht x
    (printedLiteralSuccessorFields_at S hc E t r p' x q.1) w,q.2)
  obtain ⟨i,hi,hBody⟩ := printedNumberedBody_at_fixed_parent S hc E r s hs hlt p h x parent (n,B.2) hB
  have unused : i∉Used := by
    intro hi
    have hRaw := hFresh i hi
    rw [hBody] at hRaw
    exact (lt_irrefl _) hRaw
  have hFields : printedLiteralSuccessorFields_at S hc E r s p x i=printedRetunedBodyFields E r s P B n := by
    rw [printedLiteralSuccessorFields_at_with_parent S hc E r s p x parent i hi,hBody]
    rfl
  have hRender : renderedPrintedOutput S hc E x r i=renderPrintedSuccessor E mark (n,B.2) P.1 P.2 := by
    rw [renderedPrintedOutput_successor_data S hc E r s hs hlt p h x i]
    dsimp only
    rw [hBody]
    cases p with
    | none => rfl
    | some q =>
      change q.parent i=parent at hi
      simp only [P,printedCatalogueParentData,hi]
  have hLabel : (renderedPrintedOutput S hc E x r i).label=n::printedRetunedBodyTail P B := by
    rw [hRender]
    rfl
  have hWord : (renderedPrintedOutput S hc E x r i).word=w := by
    rw [hRender]
    rfl
  refine ⟨i,unused,hi,hBody,?_,?_⟩
  · intro q hq
    let u := low q
    have hK : (printedLookupVariableRestriction tag r u.1.1 u.1.2,u.2)∈
        printedRetunedClassBank S hc tag E r s t hs hlt p h hts htl p' ht x parent B lower upper :=
      List.mem_append_left _ (List.mem_map_of_mem (List.mem_map_of_mem hq))
    have he := hTest _ hK
    rw [printedLookupVariableRestriction_eval] at he
    change (Eq.mp (congrArg Shape.Entry h) (C r i) : ℕ→Bool) q.1=q.2
    rw [printedConcreteMasterCorpus_succ_read S hc tag E Q T r s hs hlt p h x i q.1]
    unfold printedCorpusSuccessorBit
    dsimp only
    rw [hFields]
    exact he
  · intro q hq
    let u := high q
    have hK : (printedLookupVariableLabel tag t (printedRetunedBodyTail P B) u.1,u.2)∈
        printedRetunedClassBank S hc tag E r s t hs hlt p h hts htl p' ht x parent B lower upper :=
      List.mem_append_right _ (List.mem_map_of_mem (List.mem_map_of_mem hq))
    have he := hTest _ hK
    rw [printedLookupVariableLabel_eval] at he
    change (Eq.mp (congrArg Shape.Entry ht) (C t q.1) : ℕ→Bool) i=q.2
    rw [printedConcreteMasterCorpus_succ_read S hc tag E Q T t r hts htl p' ht x q.1 i]
    unfold printedCorpusSuccessorBit
    dsimp only
    rw [hLabel,hWord]
    exact he

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedActualCorpus_retuned_class_at_register

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem printedOneSideClassKey_joint_test {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (t r : Rank a) (hs : r.1+1=t.1) (hlt : r.1<t.1) (p : Option (ParentSpec t))
    (h : (printedDiagramSpec S).shape t=.successor ⟨r,hlt⟩ hs p)
    (x : Diagram (printedDiagramSpec S)) (H : Set (PrintedAlphabetName (printedDiagramSpec S) r))
    (tests : List (ℕ×ℕ))
    (hTests : ∀ q∈tests, printedOneSideClassKey S hc E t r hs hlt p h x H q.1 ≠
      printedOneSideClassKey S hc E t r hs hlt p h x H q.2) :
    ∃ W : PrintedOneSideTestWords (printedDiagramSpec S) r H,
      ∀ q∈tests, printedOneSideClassKey S hc E t r hs hlt p h x H q.1 W ≠
        printedOneSideClassKey S hc E t r hs hlt p h x H q.2 W := by
  let D := printedDiagramSpec S
  let ref := printedLiteralRestriction D t r hs hlt p h x
  let f := printedLiteralSuccessorFields_at S hc E t r p x
  let K := printedOneSideClassKey S hc E t r hs hlt p h x H
  induction tests with
  | nil => exact ⟨⟨[],by simp⟩,by simp⟩
  | cons pr tail ih =>
    obtain ⟨U,hU⟩ : ∃ U, K pr.1 U≠K pr.2 U := by
      by_contra H
      exact hTests pr (List.mem_cons_self ..) (funext (fun U=>by by_contra hbad;exact H ⟨U,hbad⟩))
    obtain ⟨V,hV⟩ := ih (fun q hq=>hTests q (List.mem_cons_of_mem _ hq))
    refine ⟨⟨U.1++V.1,fun e he=>(List.mem_append.mp he).elim (U.2 e) (V.2 e)⟩,?_⟩
    intro q hq he
    change ref (f q.1) (U.1++V.1)=ref (f q.2) (U.1++V.1) at he
    rcases List.mem_cons.mp hq with rfl|hq
    · apply hU
      have cut := congrArg (printedTruncateRestriction U.1.length) he
      rwa [printedRestriction_truncate,printedRestriction_truncate] at cut
    · apply hV q hq
      have cut := congrArg (printedDropRestriction U.1.length) he
      rwa [printedRestriction_drop,printedRestriction_drop] at cut

set_option maxHeartbeats 3000000 in
/-- Existing class keys at the next rank, rather than raw vertices,
are the discriminants on a genuine singleton side. The test word is
constructed on the specified alphabet H, which can be precisely B′. -/
theorem printedRetunedClassBank_prepare_append {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (r s t : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (hts : r.1+1=t.1) (htl : r.1<t.1) (p' : Option (ParentSpec t))
    (ht : (printedDiagramSpec S).shape t=.successor ⟨r,htl⟩ hts p')
    (x : Diagram (printedDiagramSpec S)) (parent : ℕ) (B : NumberedSuccessorBody)
    (H : Set (PrintedAlphabetName (printedDiagramSpec S) r))
    (hH : ∀ {u v}, AlphabetNameEq (printedDiagramSpec S) x x u v → v∈H → u∈H)
    (lower upper : List (ℕ×Bool)) (hLo : (lower.map Prod.fst).Nodup)
    (hUp : (upper.map (fun q=>printedOneSideClassKey S hc E t r hts htl p' ht x H q.1)).Nodup)
    (hMark : let mark : printedAllowsMarker (printedDiagramSpec S) r s := by rw [printedAllowsMarker,h]
      ∀ q∈lower, ∀ e∈(renderedPrintedOutput S hc E x s q.1).word,
        PrintedAlphabetName.marker mark e∈H) :
    let D := printedDiagramSpec S
    ∃ W : List ℕ, (∀ j∈W, firstAlphabetOccurrence D L hc (E.read r) x j=j ∧ E.read r j∈H) ∧
      PrintedTrialLegal (printedRetunedClassBank S hc tag E r s t hs hlt p h hts htl p' ht
        x parent (B.1,B.2.1++W,B.2.2) lower upper) := by
  let D := printedDiagramSpec S
  let P := printedCatalogueParentData S hc E r p x parent
  let mark : printedAllowsMarker D r s := by rw [printedAllowsMarker,h]
  let lowerWord := fun q : ℕ => (renderedPrintedOutput S hc E x s q).word
  let markers : List (PrintedAlphabetName D r) :=
    lower.flatMap (fun q=>(lowerWord q.1).map (PrintedAlphabetName.marker mark))
  let K := printedOneSideClassKey S hc E t r hts htl p' ht x H
  let pairs := (upper.flatMap (fun q=>upper.map (fun u=>(q,u)))).filter
    (fun pr=>decide (pr.1.1≠pr.2.1))
  let tests := pairs.map (fun q=>(q.1.1,q.2.1))
  have hU : ∀ q∈tests,K q.1≠K q.2 := by
    intro q hq
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hq
    obtain ⟨hm,hn⟩ := List.mem_filter.mp hz
    obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp hm
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
    intro hk
    have hI : (K i.1,i.1)=(K j.1,j.1) := by
      have hNo : upper.Nodup := List.Nodup.of_map _ hUp
      have he := (List.nodup_map_iff_inj_on hNo).mp hUp i hi j hj hk
      subst j
      rfl
    exact (of_decide_eq_true hn) (Prod.mk.inj hI).2
  obtain ⟨Z,hZ⟩ := printedOneSideClassKey_joint_test S hc E t r hts htl p' ht x H tests hU
  let target := markers++Z.1
  let W := printedCanonicalTestNumbers D L hc E x target
  let actual := W.map (E.read r)
  obtain ⟨hNorm,hNames⟩ := printedCanonicalTestNumbers_spec D L hc E x target
  change List.Forall₂ (AlphabetNameEq D x x) target actual at hNames
  have htarg (u : PrintedAlphabetName D r) (hu : u∈target) : u∈H := by
    rcases List.mem_append.mp hu with hu|hu
    · obtain ⟨q,hq,he⟩ := List.mem_flatMap.mp hu
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
      exact hMark q hq v hv
    · exact Z.2 u hu
  refine ⟨W,fun n hn=>⟨hNorm n hn,?_⟩,?_⟩
  · have hu : E.read r n∈actual := List.mem_map_of_mem hn
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hu
    have k : j<target.length := hNames.length_eq ▸ hj
    have hn := hNames.get k hj
    have hv : AlphabetNameEq D x x target[j] (E.read r n) := he ▸ hn
    exact hH (alphabetNameEq_symm D L hc hv) (htarg _ (List.getElem_mem k))
  let C : NumberedSuccessorBody := (B.1,B.2.1++W,B.2.2)
  let Fx := printedRetunedBodyFields E r s P C 0
  let X := printedRetunedBodyWord E r s mark P C
  have hRender : ∃ A B', X=A++actual++B' := by
    refine ⟨P.2++B.2.1.map (E.read r),
      B.2.2.flatMap (fun q=>PrintedAlphabetName.marker mark (E.read s q.1)::q.2.2.map (E.read r)),?_⟩
    simp [X,printedRetunedBodyWord,C,renderPrintedSuccessor,actual,List.append_assoc]
  obtain ⟨D₀,D₁,hD⟩ := hRender
  have hLR : r≠t := fun e=> (ne_of_lt htl) (congrArg Subtype.val e)
  unfold printedRetunedClassBank
  apply printedOrdinaryTrialPattern_legal tag r t hLR
  · simp only [List.map_map,Function.comp_def]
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
        exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨q,hq,List.mem_map_of_mem he⟩)
      have hWord := printedMarkerProbes_determine_ordered_lower_word D L hc r s hs hlt p h x target
        (lowerWord i) (lowerWord j) mark
          (fun e he=>(List.mem_append.mp he).elim (markAt i hi e) (markAt j hj e))
          ((move i).trans (hp'.trans (move j).symm))
      exact printedRenderedOutput_identifies_slot S hc E s x i j hLab hWord
    simpa only [List.map_map,Function.comp_def] using HH
  · simp only [List.map_map,Function.comp_def]
    have HN : upper.Nodup := List.Nodup.of_map _ hUp
    refine List.Nodup.map_on ?_ HN
    intro i hi j hj he
    let ref := printedLiteralRestriction D t r hts htl p' ht x
    let f := printedLiteralSuccessorFields_at S hc E t r p' x
    change ref (f i.1) X=ref (f j.1) X at he
    rw [hD,List.append_assoc] at he
    have hCut := congrArg (printedDropRestriction D₀.length) he
    rw [printedRestriction_drop,printedRestriction_drop] at hCut
    have hCut := congrArg (printedTruncateRestriction actual.length) hCut
    rw [printedRestriction_truncate,printedRestriction_truncate] at hCut
    have move (i : ℕ) : ref (f i) target=ref (f i) actual :=
      printedLiteralRestriction_semantic D L hc t r hts htl p' ht ((prefixEquivalence L hc D t.1).refl x)
        (printedLiteralFieldsCorrespond_refl D L hc x (f i)) hNames
    have he' := (move i.1).trans (hCut.trans (move j.1).symm)
    have last := congrArg (printedDropRestriction markers.length) he'
    rw [printedRestriction_drop,printedRestriction_drop] at last
    by_cases e : i.1=j.1
    · exact (List.nodup_map_iff_inj_on HN).mp hUp _ hi _ hj (congrArg K e)
    · have hQ : (i.1,j.1)∈tests := by
        apply List.mem_map.mpr
        exact ⟨(i,j),List.mem_filter.mpr
          ⟨List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨j,hj,rfl⟩⟩,decide_eq_true e⟩,rfl⟩
      exact False.elim (hZ _ hQ last)

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedRetunedClassBank_prepare_append

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem printedForall₂_take {A B : Type*} {R : A→B→Prop} {U : List A} {V : List B}
    (h : List.Forall₂ R U V) (n : ℕ) : List.Forall₂ R (U.take n) (V.take n) := by
  induction h generalizing n with
  | nil => cases n <;> exact .nil
  | cons he _ ih => cases n with
    | zero => exact .nil
    | succ n => exact .cons he (ih n)

theorem printedLegalSuccessorBody_append_main {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Rank a)) (E : PrintedAlphabetEnumerators D)
    (r s : Rank a) (x : Diagram D) (A : NumberedSuccessorBody) (U : List ℕ)
    (ha : LegalNumberedSuccessorBody D L hc s r (E.read s) (E.read r) x A)
    (hU : ∀ e∈U, firstAlphabetOccurrence D L hc (E.read r) x e=e) :
    LegalNumberedSuccessorBody D L hc s r (E.read s) (E.read r) x (A.1,A.2.1++U,A.2.2) := by
  refine ⟨ha.1,ha.2.1,fun e he=>?_⟩
  change e∈(A.2.1++U)++A.2.2.flatMap (fun q=>q.2.2) at he
  rcases List.mem_append.mp he with he|he
  · rcases List.mem_append.mp he with h|h
    · exact ha.2.2 e (List.mem_append_left _ h)
    · exact hU e h
  · exact ha.2.2 e (List.mem_append_right _ he)

theorem printedLegalSuccessorBody_take_main {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Rank a)) (E : PrintedAlphabetEnumerators D)
    (r s : Rank a) (x : Diagram D) (A : NumberedSuccessorBody) (n : ℕ)
    (ha : LegalNumberedSuccessorBody D L hc s r (E.read s) (E.read r) x A) :
    LegalNumberedSuccessorBody D L hc s r (E.read s) (E.read r) x (A.1,A.2.1.take n,A.2.2) := by
  refine ⟨ha.1,ha.2.1,fun e he=>ha.2.2 e ?_⟩
  change e∈A.2.1.take n++A.2.2.flatMap (fun q=>q.2.2) at he
  rcases List.mem_append.mp he with h|h
  · exact List.mem_append_left _ (List.mem_of_mem_take h)
  · exact List.mem_append_right _ h

set_option maxHeartbeats 1800000 in
theorem printedSharedClass_append_actual_main_incidence {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r s : Rank a)
    (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S)) (i p₀ q₀ : ℕ)
    (hi : printedHasParent (D:=printedDiagramSpec S) p p₀ i)
    (U : List ℕ)
    (hU : ∀ e∈U, firstAlphabetOccurrence (printedDiagramSpec S) L hc (E.read r) x e=e) :
    let D := printedDiagramSpec S
    let A := printedNumberedBodyAt S hc E r s x i
    let X := printedSharedClassKeyLeft S hc E r s hs hlt p h x y
    let Y := printedSharedClassKeyRight S hc E r s hs hlt p h x y
    ∃ i', printedHasParent (D:=D) p p₀ i' ∧
      printedNumberedBodyAt S hc E r s x i'=(A.1,A.2.1++U,A.2.2) ∧
      (((∃ j, printedHasParent (D:=D) p q₀ j ∧ X i'=Y j) →
        (∃ j, printedHasParent (D:=D) p q₀ j ∧ X i=Y j)) ∧
      (∀ V : List ℕ, (∀ e∈V, firstAlphabetOccurrence D L hc (E.read r) y e=e) →
        List.Forall₂ (fun u v=>PrintedSharedLetterTestEq D r s hs hlt p h x y
          (E.read r u) (E.read r v)) U V →
        (∃ j, printedHasParent (D:=D) p q₀ j ∧ X i=Y j) →
        ∃ j, printedHasParent (D:=D) p q₀ j ∧ X i'=Y j)) := by
  let D := printedDiagramSpec S
  let X := printedSharedClassKeyLeft S hc E r s hs hlt p h x y
  let Y := printedSharedClassKeyRight S hc E r s hs hlt p h x y
  let body := printedNumberedBodyAt S hc E r s
  let A := body x i
  let H := PrintedSharedLetterTestEq D r s hs hlt p h x y
  let P := printedCatalogueParentData S hc E r p x p₀
  let Q := printedCatalogueParentData S hc E r p y q₀
  let tr := fun t : ℕ×ℕ×List ℕ=>(E.read s t.1,t.2.1,t.2.2.map (E.read r))
  let pack (b : NumberedSuccessorBody) (p : List ℕ × List (PrintedAlphabetName D r)) : PrintedLiteralSuccessorFields D r s :=
    (b.1,p.1,p.2,b.2.1.map (E.read r),b.2.2.map tr)
  obtain ⟨i',hi',hA'⟩ := printedNumberedBody_at_fixed_parent S hc E r s hs hlt p h x p₀ _
    (printedLegalSuccessorBody_append_main D L hc E r s x A U (printedNumberedBodyAt_legal S hc E r s x i) hU)
  have recog (l j : ℕ) (hl : printedHasParent (D:=D) p p₀ l) (hj : printedHasParent (D:=D) p q₀ j) :
      X l=Y j ↔ PrintedSharedFieldsCorrespond D r s hs hlt p h x y (pack (body x l) P) (pack (body y j) Q) := by
    rw [printedSharedClass_left_eq_right_iff,
        printedLiteralSuccessorFields_at_with_parent S hc E r s p x p₀ l hl,
        printedLiteralSuccessorFields_at_with_parent S hc E r s p y q₀ j hj]
  refine ⟨i',hi',hA',?_⟩
  constructor
  · rintro ⟨j',hj',hEq⟩
    let n := A.2.1.length
    obtain ⟨j,hj,hB⟩ := printedNumberedBody_at_fixed_parent S hc E r s hs hlt p h y q₀ _
      (printedLegalSuccessorBody_take_main D L hc E r s y (body y j') n
        (printedNumberedBodyAt_legal S hc E r s y j'))
    have hC := (recog i' j' hi' hj').mp hEq
    change body x i'=(A.1,A.2.1++U,A.2.2) at hA'
    rw [hA'] at hC
    refine ⟨j,hj,(recog i j hi hj).mpr ?_⟩
    change body y j=((body y j').1,(body y j').2.1.take n,(body y j').2.2) at hB
    rw [hB]
    refine ⟨hC.1,hC.2.1,hC.2.2.1,?_ ,hC.2.2.2.2⟩
    change List.Forall₂ H (A.2.1.map (E.read r)) (((body y j').2.1.take n).map (E.read r))
    rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff]
    have he : List.Forall₂ H ((A.2.1++U).map (E.read r)) ((body y j').2.1.map (E.read r)) := hC.2.2.2.1
    rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff] at he
    have hCut := printedForall₂_take he n
    unfold n at hCut
    rw [List.take_left] at hCut
    exact hCut

  · rintro V hV hWords ⟨j,hj,hEq⟩
    obtain ⟨j',hj',hB'⟩ := printedNumberedBody_at_fixed_parent S hc E r s hs hlt p h y q₀ _
      (printedLegalSuccessorBody_append_main D L hc E r s y (body y j) V
        (printedNumberedBodyAt_legal S hc E r s y j) hV)
    have hC := (recog i j hi hj).mp hEq
    refine ⟨j',hj',(recog i' j' hi' hj').mpr ?_⟩
    change body x i'=(A.1,A.2.1++U,A.2.2) at hA'
    change body y j'=((body y j).1,(body y j).2.1++V,(body y j).2.2) at hB'
    rw [hA',hB']
    refine ⟨hC.1,hC.2.1,hC.2.2.1,?_ ,hC.2.2.2.2⟩
    change List.Forall₂ H ((A.2.1++U).map (E.read r)) (((body y j).2.1++V).map (E.read r))
    rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff]
    have he : List.Forall₂ H (A.2.1.map (E.read r)) ((body y j).2.1.map (E.read r)) := hC.2.2.2.1
    rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff] at he
    exact printedForall₂_append he hWords

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedSharedClass_append_actual_main_incidence

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem printedNextShared_actual_normalized_mate_word {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r s : Rank a)
    (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S)) (W : List ℕ)
    (hW : ∀ i∈W, E.read r i∈PrintedNextSharedNamesLeft (printedDiagramSpec S) r s hs hlt p h x y) :
    ∃ V : List ℕ, (∀ e∈V, firstAlphabetOccurrence (printedDiagramSpec S) L hc (E.read r) y e=e) ∧
        List.Forall₂ (fun u v=>PrintedSharedLetterTestEq (printedDiagramSpec S) r s hs hlt p h x y
          (E.read r u) (E.read r v)) W V := by
  let D := printedDiagramSpec S
  induction W with
  | nil => exact ⟨[],by simp,.nil⟩
  | cons i W ih =>
    obtain ⟨f,hf⟩ := hW i (List.mem_cons_self ..)
    obtain ⟨V,hC,hP⟩ := ih (fun q hq=>hW _ (List.mem_cons_of_mem _ hq))
    let j := printedFirstNameIndex D L hc E y f
    have hj := printedFirstNameIndex_represents D L hc E y f
    refine ⟨j::V,fun q hq=>(List.mem_cons.mp hq).elim (fun e=>e.symm ▸ hj.1) (hC q),.cons ?_ hP⟩
    have sem (v : PrintedAlphabetName D s) := printedSuccessorLetterValue_semantic D L hc r s hs hlt p h
      ((prefixEquivalence L hc D r.1).refl y) (E.read r j) f v v hj.2 (alphabetNameEq_refl D L hc y v)
    exact ⟨hf.1.trans (sem (.dummy s)).1.symm,fun u v huv=>(hf.2 u v huv).trans (sem v).2.symm⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedNextShared_actual_normalized_mate_word

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

set_option maxHeartbeats 3400000 in
/-- At a new first-successor class, realize all requested common
lower bits and all forced-singleton upper bits in one actual lookup.
The bank is on the alphabet B′ in the two-sided case and on the
whole side in the one-sided case, as in the printed argument. -/
theorem printedActualCorpus_new_first_class_donor {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (parts : ℕ→Set ℕ) (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈parts i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (r s t : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1)
    (p : Option (ParentSpec r)) (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (hts : r.1+1=t.1) (htl : r.1<t.1) (p' : Option (ParentSpec t))
    (ht : (printedDiagramSpec S).shape t=.successor ⟨r,htl⟩ hts p')
    (x y : Diagram (printedDiagramSpec S)) (parent other i₀ part : ℕ)
    (hPar : printedHasParent (D:=printedDiagramSpec S) p parent i₀)
    (hPair : PrintedPairedCatalogueParent S hc E r s hs hlt p h x y parent other)
    (both : Bool)
    (hKind : let D := printedDiagramSpec S
      (∃ j, printedHasParent (D:=D) p other j ∧
       printedSharedClassKeyLeft S hc E r s hs hlt p h x y i₀ =
         printedSharedClassKeyRight S hc E r s hs hlt p h x y j) ↔ both=true)
    (lower upper : List (ℕ×Bool)) (Used : Finset ℕ)
    (hLo : (lower.map Prod.fst).Nodup)
    (hCommon : ∀ q∈lower, ∀ e∈(renderedPrintedOutput S hc E x s q.1).word,
      e∈PrintedSharedNamesLeft (printedDiagramSpec S) x y s)
    (hUp : let D := printedDiagramSpec S
      let H : Set (PrintedAlphabetName D r) :=
        if both then PrintedNextSharedNamesLeft D r s hs hlt p h x y else univ
      (upper.map (fun q=>printedOneSideClassKey S hc E t r hts htl p' ht x H q.1)).Nodup) :
    let D := printedDiagramSpec S
    let T := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
    let C := printedConcreteMasterCorpus S hc tag E Q T x
    let X := printedSharedClassKeyLeft S hc E r s hs hlt p h x y
    let Y := printedSharedClassKeyRight S hc E r s hs hlt p h x y
    ∃ i, printedHasParent (D:=D) p parent i ∧
      (∀ j∈Used,X i≠X j) ∧
      ((∃ j, printedHasParent (D:=D) p other j ∧ X i=Y j) ↔ both=true) ∧
      (∀ q∈lower, (Eq.mp (congrArg Shape.Entry h) (C r i) : ℕ→Bool) q.1=q.2) ∧
      (∀ q∈upper, (Eq.mp (congrArg Shape.Entry ht) (C t q.1) : ℕ→Bool) i=q.2) := by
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
  obtain ⟨W,hNorm,hBank⟩ := printedRetunedClassBank_prepare_append S hc tag E r s t hs hlt p h hts htl p' ht
    x parent B H (fun {_ _}=>hH) lower upper hLo hUp hMark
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
  let bank := printedRetunedClassBank S hc tag E r s t hs hlt p h hts htl p' ht x parent B' lower upper
  obtain ⟨n,_,hn,hN⟩ := hA part bank (U.sup id+1) hBank
  have fresh (j : ℕ) (hj : j∈Used) : (printedNumberedBodyAt S hc E r s x j).1<n :=
    Nat.lt_of_succ_le ((Nat.succ_le_succ (Finset.le_sup (f:=id) (Finset.mem_image_of_mem _ hj))).trans hn)
  obtain ⟨i,_,hi,hI,hReadL,hReadU⟩ := printedActualCorpus_retuned_class_at_register S hc tag E Q A
    r s t hs hlt p h hts htl p' ht x parent n B' hB' lower upper Used fresh hN
  obtain ⟨i'',hi'',hI'',hEq⟩ := printedSharedClass_retune_same_incidence S hc E r s hs hlt p h x y
    i' parent other parent other n hi' hPair hPair
  have hKey : X i=X i'' := by
    apply funext
    intro Z
    unfold X printedSharedClassKeyLeft
    rw [printedLiteralSuccessorFields_at_with_parent S hc E r s p x parent i hi,
        printedLiteralSuccessorFields_at_with_parent S hc E r s p x parent i'' hi'',hI,hI'',hB]
  refine ⟨i,hi,?_,?_ ,hReadL,hReadU⟩
  · intro j hj he
    have hm := printedSharedClassKeyLeft_recovers_m S hc E r s hs hlt p h x y i j he
    rw [hI] at hm
    exact (not_le_of_gt (fresh j hj)) hm.le
  · change (∃ j, printedHasParent (D:=D) p other j ∧ X i=Y j) ↔ both=true
    change (∃ j, printedHasParent (D:=D) p other j ∧ X i'=Y j) ↔
      (∃ j, printedHasParent (D:=D) p other j ∧ X i''=Y j) at hEq
    rw [hKey,←hEq]
    exact hKind'

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedActualCorpus_new_first_class_donor

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem printedOneSideClassKey_recovers_m {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r s : Rank a)
    (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x : Diagram (printedDiagramSpec S)) (H : Set (PrintedAlphabetName (printedDiagramSpec S) s))
    (i j : ℕ)
    (he : printedOneSideClassKey S hc E r s hs hlt p h x H i =
      printedOneSideClassKey S hc E r s hs hlt p h x H j) :
    (printedNumberedBodyAt S hc E r s x i).1=(printedNumberedBodyAt S hc E r s x j).1 := by
  have he' := congrArg (fun (w : PrintedRestrictionCode)=>w.1) (congrFun he ⟨[],by simp⟩)
  exact he'

set_option maxHeartbeats 2700000 in
/-- A new extra class, including the actual prescribed class bits.
There is no forced singleton at this position, hence no upper demand.
Its class key itself avoids every old representative, not only the
finite list of occupied vertex indices. -/
theorem printedActualCorpus_new_extra_class_donor {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (parts : ℕ→Set ℕ) (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈parts i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (r s t : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1)
    (p : Option (ParentSpec r)) (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (hts : r.1+1=t.1) (htl : r.1<t.1) (p' : Option (ParentSpec t))
    (ht : (printedDiagramSpec S).shape t=.successor ⟨r,htl⟩ hts p')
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
  obtain ⟨W,hW,hBank⟩ := printedRetunedClassBank_prepare_append S hc tag E r s t hs hlt p h hts htl p' ht
    x parent B univ (fun {_ _} _ _ => mem_univ _) lower [] hLo (by simp) (fun _ _ _ _=>mem_univ _)
  let B' : NumberedSuccessorBody := (0,W,[])
  have hB : LegalNumberedSuccessorBody D L hc s r (E.read s) (E.read r) x B' := by
    simpa [B',LegalNumberedSuccessorBody,numberedLowerNames,numberedUpperNames] using fun j hj=>(hW j hj).1
  have hBank : PrintedTrialLegal (printedRetunedClassBank S hc tag E r s t hs hlt p h hts htl p' ht
    x parent B' lower []) := by
    simpa [B,B'] using hBank
  let U := Used.image (fun j=>(printedNumberedBodyAt S hc E r s x j).1)
  let bank := printedRetunedClassBank S hc tag E r s t hs hlt p h hts htl p' ht x parent B' lower []
  obtain ⟨n,_,hn,hN⟩ := hA part bank (U.sup id+1) hBank
  have fresh (j : ℕ) (hj : j∈Used) : (printedNumberedBodyAt S hc E r s x j).1<n :=
    Nat.lt_of_succ_le ((Nat.succ_le_succ (Finset.le_sup (f:=id) (Finset.mem_image_of_mem _ hj))).trans hn)
  obtain ⟨i,_,hi,hI,hRead,_⟩ := printedActualCorpus_retuned_class_at_register S hc tag E Q A
    r s t hs hlt p h hts htl p' ht x parent n B' hB lower [] Used fresh hN
  refine ⟨i,hi,?_,hRead⟩
  intro j hj hEq
  have hm := printedOneSideClassKey_recovers_m S hc E r s hs hlt p h x H i j hEq
  rw [hI] at hm
  exact (not_le_of_gt (fresh j hj)) hm.le

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedActualCorpus_new_extra_class_donor
