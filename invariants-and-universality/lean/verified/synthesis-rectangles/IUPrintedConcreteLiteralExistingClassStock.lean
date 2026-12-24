import IUPrintedCorpusHiddenClassDonorStock
import IUPrintedConcreteExistingClassSemanticStock
import IUPrintedPairedExistingClassExecutionStock
import IUPrintedActualMasterOrdinaryScoreFamilyStock

universe u v

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 3600000

theorem printedHiddenLowerTrial_legal {a : Ordinal.{u}}
    (tag : Rank a↪ℕ) (r : Rank a)
    (low : List ((List ℕ × PrintedRestrictionTemplate) × Bool))
    (hLow : (low.map Prod.fst).Nodup)
    (hVar : ∀ q∈low, ∃ b∈q.1.2.2.2.2.2, ∃ c, b.2.1=Sum.inr c) :
    PrintedTrialLegal
      (low.map (fun q=>(printedLookupTemplate tag r (printedPlainTrialString q.1.1) q.1.2,q.2))) := by
  apply (printedTrialLegal_iff_distinct_templates _).mpr
  constructor
  · intro k hk
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hk
    obtain ⟨b,hb,c,hc⟩ := hVar q hq
    exact ⟨c,printedLookupTemplate_hasVariable_triple tag r _ _ b hb c hc⟩
  · have hI : Injective (fun k : List ℕ×PrintedRestrictionTemplate=>
        printedLookupTemplate tag r (printedPlainTrialString k.1) k.2) := by
      intro i j he
      have h : (r,printedPlainTrialString i.1,i.2)=(r,printedPlainTrialString j.1,j.2) :=
        printedLookupTemplate_injective tag he
      exact Prod.ext (printedPlainTrialString_injective (Prod.mk.inj (Prod.mk.inj h).2).1)
        (Prod.mk.inj (Prod.mk.inj h).2).2
    simpa only [List.map_map,Function.comp_def] using hLow.map hI

theorem printedActualCorpus_terminal_hidden_trial {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (parts : ℕ→Set ℕ) (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈parts i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1)
    (p : Option (ParentSpec r)) (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x : Diagram (printedDiagramSpec S)) (parent i₀ part : ℕ)
    (hPar : printedHasParent (D:=printedDiagramSpec S) p parent i₀)
    (H : Set (PrintedAlphabetName (printedDiagramSpec S) s))
    (hH : ∀ {u v}, AlphabetNameEq (printedDiagramSpec S) x x u v → v∈H → u∈H)
    (W : List (ℕ×ℕ×List ℕ)) (hW : W≠[])
    (hHidden : ∀ q∈W, E.read s q.1∉H)
    (hLegal : LegalNumberedSuccessorBody (printedDiagramSpec S) L hc s r (E.read s) (E.read r) x
      (printedSpliceHiddenNumbered (fun n=>decide (E.read s n∈H)) 0 (printedNumberedBodyAt S hc E r s x i₀) W))
    (lower : List (ℕ×Bool)) (Used : Finset ℕ)
    (hTests : let D := printedDiagramSpec S
      let P := printedCatalogueParentData S hc E r p x parent
      let F := printedSplicedHiddenFields E r s P.1 P.2 (fun n=>decide (E.read s n∈H))
        (printedNumberedBodyAt S hc E r s x i₀) W
      let l := lower.map (fun q => let v := renderedPrintedOutput S hc E x s q.1
        ((v.label,printedSuccessorTemplateRestrict D r s hs hlt p h x F v.word),q.2))
      (l.map Prod.fst).Nodup ∧
      ∀ q∈l, ∃ b∈q.1.2.2.2.2.2, ∃ c, b.2.1=Sum.inr c) :
    let D := printedDiagramSpec S
    let T := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
    let C := printedConcreteMasterCorpus S hc tag E Q T x
    ∃ i∉Used, printedHasParent (D:=D) p parent i ∧
      (∀ Z : List (PrintedAlphabetName D s), (∀ e∈Z,e∈H) →
        printedLiteralRestriction D r s hs hlt p h x (printedLiteralSuccessorFields_at S hc E r s p x i) Z =
          printedLiteralRestriction D r s hs hlt p h x (printedLiteralSuccessorFields_at S hc E r s p x i₀) Z) ∧
      (∀ j, (∀ q∈(renderedPrintedOutput S hc E x s j).word, q∈H) →
        (Eq.mp (congrArg Shape.Entry h) (C r i) : ℕ→Bool) j=
          (Eq.mp (congrArg Shape.Entry h) (C r i₀) : ℕ→Bool) j) ∧
      (∀ q∈lower, (Eq.mp (congrArg Shape.Entry h) (C r i) : ℕ→Bool) q.1=q.2) := by
  let D := printedDiagramSpec S
  let T := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
  let C := printedConcreteMasterCorpus S hc tag E Q T x
  let B := printedNumberedBodyAt S hc E r s x i₀
  let keep := fun n : ℕ => decide (E.read s n∈H)
  let P := printedCatalogueParentData S hc E r p x parent
  let F := printedSplicedHiddenFields E r s P.1 P.2 keep B W
  let mark : printedAllowsMarker D r s := by rw [printedAllowsMarker,h]
  let l := fun q : ℕ×Bool => let v := renderedPrintedOutput S hc E x s q.1
    ((v.label,printedSuccessorTemplateRestrict D r s hs hlt p h x F v.word),q.2)

  let fₗ := fun q : (List ℕ×PrintedRestrictionTemplate)×Bool =>
    (printedLookupTemplate tag r (printedPlainTrialString q.1.1) q.1.2,q.2)
  let bank := (lower.map l).map fₗ
  have hLT : PrintedTrialLegal bank := printedHiddenLowerTrial_legal tag r (lower.map l) hTests.1 hTests.2
  obtain ⟨f,hf,hF⟩ := printedActualCorpus_hidden_restriction S hc E r s hs hlt p h x parent i₀
    hPar H (fun {_ _} => hH) W hW hHidden hLegal
  have hFinite : (f ⁻¹' (↑Used : Set ℕ)).Finite := Used.finite_toSet.preimage hf.injOn
  obtain ⟨k,hk⟩ := hFinite.bddAbove
  obtain ⟨n,_,hn,hA'⟩ := hA part bank (k+1) hLT
  have hFresh : f n∉Used := fun hh => (not_le_of_gt (Nat.lt_add_one k)) (hn.trans (hk hh))
  obtain ⟨hFields,_,_⟩ := printedSplicedHiddenFields_realization S hc E r s hs hlt p h
    x parent (f n) n (hF n).1 keep B W (hF n).2.1 mark
  refine ⟨f n,hFresh,(hF n).1,(hF n).2.2,?_,?_⟩
  · intro j hj
    change (Eq.mp (congrArg Shape.Entry h) (C r (f n)) : ℕ→Bool) j =
      (Eq.mp (congrArg Shape.Entry h) (C r i₀) : ℕ→Bool) j
    rw [printedConcreteMasterCorpus_succ_read S hc tag E Q T r s hs hlt p h x (f n) j,
      printedConcreteMasterCorpus_succ_read S hc tag E Q T r s hs hlt p h x i₀ j]
    exact congrArg (T r (renderedPrintedOutput S hc E x s j).label) ((hF n).2.2 _ hj)
  · intro q hq
    have hMem : fₗ (l q) ∈ bank :=
      List.mem_map_of_mem (List.mem_map_of_mem hq)
    have he := hA' _ hMem
    change A (printedTrialEval n (printedLookupTemplate tag r (printedPlainTrialString (l q).1.1)
      (l q).1.2))=q.2 at he
    rw [printedLookupTemplate_eval,printedTrialEval_plain] at he
    change A (printedLookupKey tag r (renderedPrintedOutput S hc E x s q.1).label
      (printedRestrictionTemplateEval n (printedSuccessorTemplateRestrict D r s hs hlt p h x F
        (renderedPrintedOutput S hc E x s q.1).word)))=q.2 at he
    rw [printedSuccessorTemplateRestrict_eval,←hFields] at he
    change (Eq.mp (congrArg Shape.Entry h) (C r (f n)) : ℕ→Bool) q.1=q.2
    rw [printedConcreteMasterCorpus_succ_read S hc tag E Q T r s hs hlt p h x (f n) q.1]
    exact he

theorem printedActualCorpus_terminal_hidden_donor {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (parts : ℕ→Set ℕ) (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈parts i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1)
    (p : Option (ParentSpec r)) (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x : Diagram (printedDiagramSpec S)) (parent i₀ part : ℕ)
    (hPar : printedHasParent (D:=printedDiagramSpec S) p parent i₀)
    (H : Set (PrintedAlphabetName (printedDiagramSpec S) s))
    (hH : ∀ {u v}, AlphabetNameEq (printedDiagramSpec S) x x u v → v∈H → u∈H)
    (d : PrintedAlphabetName (printedDiagramSpec S) s) (hd : d∉H)
    (lower : List (ℕ×Bool)) (Used : Finset ℕ)
    (hLo : (lower.map Prod.fst).Nodup)
    (hPrivate : ∀ q∈lower, ∃ e∈(renderedPrintedOutput S hc E x s q.1).word,e∉H) :
    let D := printedDiagramSpec S
    let T := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
    let C := printedConcreteMasterCorpus S hc tag E Q T x
    ∃ i∉Used, printedHasParent (D:=D) p parent i ∧
      (∀ Z : List (PrintedAlphabetName D s), (∀ e∈Z,e∈H) →
        printedLiteralRestriction D r s hs hlt p h x (printedLiteralSuccessorFields_at S hc E r s p x i) Z =
          printedLiteralRestriction D r s hs hlt p h x (printedLiteralSuccessorFields_at S hc E r s p x i₀) Z) ∧
      (∀ j, (∀ q∈(renderedPrintedOutput S hc E x s j).word, q∈H) →
        (Eq.mp (congrArg Shape.Entry h) (C r i) : ℕ→Bool) j=
          (Eq.mp (congrArg Shape.Entry h) (C r i₀) : ℕ→Bool) j) ∧
      (∀ q∈lower, (Eq.mp (congrArg Shape.Entry h) (C r i) : ℕ→Bool) q.1=q.2) := by
  let D := printedDiagramSpec S
  let P := printedCatalogueParentData S hc E r p x parent
  let V := printedNumberedBodyAt S hc E r s x i₀
  let keep := fun n : ℕ => decide (E.read s n∈H)
  let mark : printedAllowsMarker D r s := by rw [printedAllowsMarker,h]
  let w₀ := fun i=>(renderedPrintedOutput S hc E x s i).word
  let probe : List (PrintedAlphabetName D r) :=
    lower.flatMap (fun q=>(w₀ q.1).map (PrintedAlphabetName.marker mark))
  let tests := printedCanonicalTestNumbers D L hc E x probe
  have hTest := printedCanonicalTestNumbers_spec D L hc E x probe
  let W := tests
  have hNorm : ∀ z∈W,firstAlphabetOccurrence D L hc (E.read r) x z=z := hTest.1
  have hProbe : List.Forall₂ (AlphabetNameEq D x x) probe (W.map (E.read r)) := hTest.2
  let pick := fun e : PrintedAlphabetName D s => printedFirstNameIndex D L hc E x e
  let names : List (PrintedAlphabetName D s) := d::lower.flatMap
    (fun q=>(w₀ q.1).filter (fun e=>decide (e∉H)))
  let K := (names.map pick).toFinset.toList
  have hPick (e : PrintedAlphabetName D s) : firstAlphabetOccurrence D L hc (E.read s) x (pick e)=pick e ∧
      AlphabetNameEq D x x (E.read s (pick e)) e := printedFirstNameIndex_represents D L hc E x e
  have hK (e : PrintedAlphabetName D s) (he : e∈names) : pick e∈K :=
    Finset.mem_toList.mpr (List.mem_toFinset.mpr (List.mem_map_of_mem he))
  have hPrivateKey (j : ℕ) (hj : j∈K) : E.read s j∉H := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_toList.mp hj))
    have he' : e∉H := by
      rcases List.mem_cons.mp he with he|he
      · exact he ▸ hd
      obtain ⟨_,_,ho⟩ := List.mem_flatMap.mp he
      exact of_decide_eq_true (List.mem_filter.mp ho).2
    intro he
    exact he' (hH (alphabetNameEq_symm D L hc (hPick e).2) he)
  have hCanonical (j : ℕ) (hj : j∈K) : firstAlphabetOccurrence D L hc (E.read s) x j=j := by
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_toList.mp hj))
    exact (hPick e).1
  let W₀ := printedHiddenTriplesFromKeys K W
  have hKeylist : W₀.map Prod.fst=K := printedHiddenTriplesFromKeys_keys K W
  have hk₀ : K≠[] := fun h=>List.not_mem_nil (h ▸ hK d (List.mem_cons_self ..))
  have hw₀ : W₀≠[] := fun h=>hk₀ (hKeylist ▸ (show W₀.map Prod.fst=[] from by rw [h]; rfl))
  have hMember (q : ℕ×ℕ×List ℕ) (hq : q∈W₀) : q.1∈K :=
    hKeylist ▸ List.mem_map_of_mem hq
  have hKeyMember (j : ℕ) (hj : j∈K) : ∃ q∈W₀, q.1=j := List.mem_map.mp (hKeylist.symm ▸ hj)
  let F := printedSplicedHiddenFields E r s P.1 P.2 keep V W₀
  have hLegal : LegalNumberedSuccessorBody D L hc s r (E.read s) (E.read r) x
      (printedSpliceHiddenNumbered keep 0 V W₀) := by
    have hV := printedNumberedBodyAt_legal S hc E r s x i₀
    have hLeft :
        numberedLowerNames (printedSpliceHiddenNumbered keep 0 V W₀)=
           (V.2.2.filter fun t=>keep t.1).map Prod.fst ++ K := by
      simp only [numberedLowerNames,printedSpliceHiddenNumbered,printedMoveHiddenTriples,List.map_append,
        List.map_map,Function.comp_def,hKeylist]
    have hOldSub : ∀ j∈(V.2.2.filter fun t=>keep t.1).map Prod.fst,j∈numberedLowerNames V := by
      intro j hj
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hj
      exact List.mem_map_of_mem (List.mem_of_mem_filter hz)
    refine ⟨?_,?_,?_⟩
    · rw [hLeft]
      refine List.nodup_append.mpr ⟨?_,Finset.nodup_toList _,?_⟩
      · exact (List.Sublist.map _ List.filter_sublist).nodup hV.1
      · intro i hi j hj he
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hi
        exact (hPrivateKey j hj) (he ▸ of_decide_eq_true (List.mem_filter.mp hz).2)
    · intro j hj
      rw [hLeft] at hj
      exact (List.mem_append.mp hj).elim (fun ha=>hV.2.1 _ (hOldSub _ ha)) (hCanonical j)
    · intro j hj
      change j∈V.2.1++((V.2.2.filter fun t=>keep t.1)++printedMoveHiddenTriples 0 W₀).flatMap
        (fun z=>z.2.2) at hj
      rw [List.flatMap_append,←List.append_assoc] at hj
      rcases List.mem_append.mp hj with hOld|hNew
      · apply hV.2.2
        apply List.mem_append.mpr
        rcases List.mem_append.mp hOld with hList|hRest
        · exact Or.inl hList
        · obtain ⟨z,hz,he⟩ := List.mem_flatMap.mp hRest
          exact Or.inr (List.mem_flatMap.mpr ⟨z,List.mem_of_mem_filter hz,he⟩)
      · obtain ⟨z,hz,hj'⟩ := List.mem_flatMap.mp hNew
        obtain ⟨z',hm',rfl⟩ := List.mem_map.mp hz
        exact hNorm j (printedHiddenTriplesFromKeys_words hm' ▸ hj')
  have hWords (i : ℕ) (hi : i∈lower.map Prod.fst) (e : PrintedAlphabetName D s) (he : e∈w₀ i) :
      PrintedAlphabetName.marker mark e∈probe := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hi
    exact List.mem_flatMap.mpr ⟨q,hq,List.mem_map_of_mem he⟩
  have hVars (q : PrintedAlphabetName D s × (ℕ⊕ℕ) × List (PrintedAlphabetName D r))
      (hq : q∈F.2.2.2.2) (c : ℕ) (hc : q.2.1=Sum.inr c) :
      q.2.2=W.map (E.read r) := by
    rcases List.mem_append.mp hq with hq|hq
    · obtain ⟨z,_,rfl⟩ := List.mem_map.mp hq
      cases hc
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hq
      exact congrArg (List.map (E.read r)) (printedHiddenTriplesFromKeys_words hz)
  have hSeen (i : ℕ) (hi : i∈lower.map Prod.fst) :
      ∃ q∈F.2.2.2.2, ∃ c, q.2.1=Sum.inr c ∧ printedSemanticKeyPositions D x q.1 (w₀ i)≠[] := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hi
    obtain ⟨e,he,hNo⟩ := hPrivate u hu
    have eN : e∈names := List.mem_cons_of_mem _ (List.mem_flatMap.mpr
      ⟨u,hu,List.mem_filter.mpr ⟨he,decide_eq_true hNo⟩⟩)
    obtain ⟨q,hq,hq'⟩ := hKeyMember (pick e) (hK e eN)
    refine ⟨(E.read s q.1,Sum.inr q.2.1,q.2.2.map (E.read r)),
      List.mem_append_right _ (List.mem_map_of_mem hq),q.2.1,rfl,?_⟩
    obtain ⟨j,hj,he'⟩ := List.mem_iff_getElem.mp he
    have hh := (printedSemanticKeyPositions_at D x (E.read s q.1) (w₀ u.1) j).mpr
      ⟨hj,by rw [he',hq']; exact (hPick e).2⟩
    exact fun e=>List.not_mem_nil (e ▸ hh)
  have low := printedHiddenRestriction_distinct S hc E r s hs hlt p h x F _
    (W.map (E.read r)) hProbe mark (lower.map Prod.fst) hLo hWords hVars hSeen
  apply printedActualCorpus_terminal_hidden_trial S hc tag E Q parts A hA r s hs hlt p h
    x parent i₀ part hPar H (fun {_ _}=>hH) W₀ hw₀
    (fun q hq=>hPrivateKey _ (hMember q hq)) hLegal lower Used
  refine ⟨?_,?_⟩
  · simpa only [List.map_map,Function.comp_def] using low
  · intro l hl
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hl
    obtain ⟨v,hv,c,hc,hVis⟩ := hSeen q.1 (List.mem_map_of_mem hq)
    exact ⟨_,printedSuccessorTemplate_visible_key D r s hs hlt p h x F _ v hv hVis,c,hc⟩


end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedActualCorpus_terminal_hidden_donor
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace PrintedConcretePairReadback
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {hc : Countable (Rank a)} {tag : Rank a↪ℕ}
    {E : PrintedAlphabetEnumerators (printedDiagramSpec S)} {Q : PrintedBottomWordCode}
    {k : Rank a} {x y : Diagram (printedDiagramSpec S)} {P : PairWindowSpec}
    {F : Bool→RawReindexing (printedDiagramSpec S)}

theorem hiddenMember_with_upper
    (parts : ℕ→Set ℕ) (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈parts i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (q r t : Rank a) (h : q.1+1=r.1) (hlt : q.1<r.1) (p : Option (ParentSpec r))
    (hShape : (printedDiagramSpec S).shape r=.successor ⟨q,hlt⟩ h p)
    (hts : r.1+1=t.1) (htl : r.1<t.1) (p' : Option (ParentSpec t))
    (hTop : (printedDiagramSpec S).shape t=.successor ⟨r,htl⟩ hts p')
    (b : Bool) (w : (scheduleNode S r).physicalParent) (i₀ : ℕ)
    (hi₀ : (actualPairRankPosition S P k r b i₀).1=w)
    (H : Set (PrintedAlphabetName (printedDiagramSpec S) q))
    (hH : ∀ {u v}, AlphabetNameEq (printedDiagramSpec S) (if b then y else x) (if b then y else x) u v →
      v∈H → u∈H)
    (d : PrintedAlphabetName (printedDiagramSpec S) q) (hd : d∉H)
    (lower upper : List (ℕ×Bool)) (hLo : (lower.map Prod.fst).Nodup)
    (hUp : (upper.map Prod.fst).Nodup)
    (hPrivate : ∀ q₀∈lower,∃ e∈(renderedPrintedOutput S hc E (if b then y else x) q
        ((F b).perm q |>.symm q₀.1)).word,e∉H)
    (Used : Finset ℕ) (part : ℕ) :
    let D := printedDiagramSpec S
    let C := printedConcreteMasterCorpus S hc tag E Q (fun r l B=>A (printedLookupKey tag r l B))
    let z := fun b=>(F b).map (if b then C y else C x)
    let X := if b then y else x
    let R := printedLiteralRestriction D r q h hlt p hShape X
    let M (i : ℕ) := printedLiteralSuccessorFields_at S hc E r q p X ((F b).perm r |>.symm i)
    ∃ i∉Used, (actualPairRankPosition S P k r b i).1=w ∧
      (∀ Z : List (PrintedAlphabetName D q), (∀ e∈Z,e∈H) → R (M i) Z=R (M i₀) Z) ∧
      (∀ z₀∈lower, occurrenceReadRaw P S k z (.bit b q r h i z₀.1)=z₀.2) ∧
      (∀ z₀∈upper, occurrenceReadRaw P S k z (.bit b r t hts z₀.1 i)=z₀.2) := by
  let D := printedDiagramSpec S
  let C := printedConcreteMasterCorpus S hc tag E Q (fun r l B=>A (printedLookupKey tag r l B))
  let old := fun b : Bool=>if b then C y else C x
  let X := if b then y else x
  let parent := printedMotionParent (F b).inverse p ((scheduleNode S r).physicalParentCode w)
  let low := lower.map (fun u=>(((F b).perm q).symm u.1,u.2))
  let high := upper.map (fun u=>(((F b).perm t).symm u.1,u.2))
  let V := Used.image (fun i=>((F b).perm r).symm i)
  let u₀ := ((F b).perm r).symm i₀
  have hLow : (low.map Prod.fst).Nodup := by
    simpa only [low,List.map_map,Function.comp_def] using hLo.map ((F b).perm q).symm.injective
  have hHigh : (high.map Prod.fst).Nodup := by
    simpa only [high,List.map_map,Function.comp_def] using hUp.map ((F b).perm t).symm.injective
  have hPriv (u : ℕ×Bool) (hu : u∈low) : ∃ e∈(renderedPrintedOutput S hc E X q u.1).word,e∉H := by
    obtain ⟨u',hu',rfl⟩ := List.mem_map.mp hu
    exact hPrivate u' hu'
  have hp : parentSpec (D.shape r)=p := by rw [hShape]; rfl
  have hPar : printedHasParent (D:=D) p parent u₀ :=
    (printedNormalize_Parent_iff S P k r (F b) b p hp w u₀).mp
      (by simpa only [u₀,Equiv.apply_symm_apply] using hi₀)
  obtain ⟨i,hi,hP,hKeep,_,hRead,hReadUpper⟩ := printedActualCorpus_hidden_donor
    S hc tag E Q parts A hA r q t h hlt p hShape hts htl p' hTop X parent u₀ part hPar H
    (fun {_ _}=>hH) d hd low high V hLow hHigh hPriv
  let i' := (F b).perm r i
  have ei : ((F b).perm r).symm i'=i := Equiv.symm_apply_apply _ _
  refine ⟨i',?_,(printedNormalize_Parent_iff S P k r (F b) b p hp w i).mpr hP,?_,?_,?_⟩
  · intro H
    have E : ((F b).perm r).symm i'∈V := Finset.mem_image_of_mem _ H
    rw [ei] at E
    exact hi E
  · intro Z hZ
    have E := hKeep Z hZ
    simpa only [ei] using E
  · intro z₀ hz
    have E := hRead (((F b).perm q).symm z₀.1,z₀.2) (List.mem_map_of_mem hz)
    have HB := printedNormalize_bit_at_image S P k F old b q r h i (((F b).perm q).symm z₀.1)
    rw [Equiv.apply_symm_apply] at HB
    apply HB.trans
    rw [occurrenceReadRaw_bit P S k old b r ⟨q,hlt⟩ h _ _ p hShape]
    cases b <;> exact E
  · intro z₀ hz
    have E := hReadUpper (((F b).perm t).symm z₀.1,z₀.2) (List.mem_map_of_mem hz)
    have HB := printedNormalize_bit_at_image S P k F old b r t hts (((F b).perm t).symm z₀.1) i
    rw [Equiv.apply_symm_apply] at HB
    apply HB.trans
    rw [occurrenceReadRaw_bit P S k old b t ⟨r,htl⟩ hts _ _ p' hTop]
    cases b <;> exact E

theorem terminal_hiddenMember
    (parts : ℕ→Set ℕ) (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈parts i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (q r : Rank a) (h : q.1+1=r.1) (hlt : q.1<r.1) (p : Option (ParentSpec r))
    (hShape : (printedDiagramSpec S).shape r=.successor ⟨q,hlt⟩ h p)
    (b : Bool) (w : (scheduleNode S r).physicalParent) (i₀ : ℕ)
    (hi₀ : (actualPairRankPosition S P k r b i₀).1=w)
    (H : Set (PrintedAlphabetName (printedDiagramSpec S) q))
    (hH : ∀ {u v}, AlphabetNameEq (printedDiagramSpec S) (if b then y else x) (if b then y else x) u v →
      v∈H → u∈H)
    (d : PrintedAlphabetName (printedDiagramSpec S) q) (hd : d∉H)
    (lower : List (ℕ×Bool)) (hLo : (lower.map Prod.fst).Nodup)
    (hPrivate : ∀ q₀∈lower,∃ e∈(renderedPrintedOutput S hc E (if b then y else x) q
        ((F b).perm q |>.symm q₀.1)).word,e∉H)
    (Used : Finset ℕ) (part : ℕ) :
    let D := printedDiagramSpec S
    let C := printedConcreteMasterCorpus S hc tag E Q (fun r l B=>A (printedLookupKey tag r l B))
    let z := fun b=>(F b).map (if b then C y else C x)
    let X := if b then y else x
    let R := printedLiteralRestriction D r q h hlt p hShape X
    let M (i : ℕ) := printedLiteralSuccessorFields_at S hc E r q p X ((F b).perm r |>.symm i)
    ∃ i∉Used, (actualPairRankPosition S P k r b i).1=w ∧
      (∀ Z : List (PrintedAlphabetName D q), (∀ e∈Z,e∈H) → R (M i) Z=R (M i₀) Z) ∧
      (∀ z₀∈lower, occurrenceReadRaw P S k z (.bit b q r h i z₀.1)=z₀.2) := by
  let D := printedDiagramSpec S
  let C := printedConcreteMasterCorpus S hc tag E Q (fun r l B=>A (printedLookupKey tag r l B))
  let old := fun b : Bool=>if b then C y else C x
  let X := if b then y else x
  let parent := printedMotionParent (F b).inverse p ((scheduleNode S r).physicalParentCode w)
  let low := lower.map (fun u=>(((F b).perm q).symm u.1,u.2))
  let V := Used.image (fun i=>((F b).perm r).symm i)
  let u₀ := ((F b).perm r).symm i₀
  have hLow : (low.map Prod.fst).Nodup := by
    simpa only [low,List.map_map,Function.comp_def] using hLo.map ((F b).perm q).symm.injective
  have hPriv (u : ℕ×Bool) (hu : u∈low) : ∃ e∈(renderedPrintedOutput S hc E X q u.1).word,e∉H := by
    obtain ⟨u',hu',rfl⟩ := List.mem_map.mp hu
    exact hPrivate u' hu'
  have hp : parentSpec (D.shape r)=p := by rw [hShape]; rfl
  have hPar : printedHasParent (D:=D) p parent u₀ :=
    (printedNormalize_Parent_iff S P k r (F b) b p hp w u₀).mp
      (by simpa only [u₀,Equiv.apply_symm_apply] using hi₀)
  obtain ⟨i,hi,hP,hKeep,_,hRead⟩ := printedActualCorpus_terminal_hidden_donor
    S hc tag E Q parts A hA r q h hlt p hShape X parent u₀ part hPar H
    (fun {_ _}=>hH) d hd low V hLow hPriv
  let i' := (F b).perm r i
  have ei : ((F b).perm r).symm i'=i := Equiv.symm_apply_apply _ _
  refine ⟨i',?_,(printedNormalize_Parent_iff S P k r (F b) b p hp w i).mpr hP,?_,?_⟩
  · intro H
    have E : ((F b).perm r).symm i'∈V := Finset.mem_image_of_mem _ H
    rw [ei] at E
    exact hi E
  · intro Z hZ
    have E := hKeep Z hZ
    simpa only [ei] using E
  · intro z₀ hz
    have E := hRead (((F b).perm q).symm z₀.1,z₀.2) (List.mem_map_of_mem hz)
    have HB := printedNormalize_bit_at_image S P k F old b q r h i (((F b).perm q).symm z₀.1)
    rw [Equiv.apply_symm_apply] at HB
    apply HB.trans
    rw [occurrenceReadRaw_bit P S k old b r ⟨q,hlt⟩ h _ _ p hShape]
    cases b <;> exact E

end PrintedConcretePairReadback
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedConcretePairReadback.hiddenMember_with_upper
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedConcretePairReadback.terminal_hiddenMember
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 2900000
namespace PrintedConcretePairReadback
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    {hc : Countable (Rank a)} {tag : Rank a↪ℕ}
    {E : PrintedAlphabetEnumerators (printedDiagramSpec S)} {Q : PrintedBottomWordCode}
    {T : Rank a→List ℕ→PrintedRestrictionCode→Bool} {k : Rank a}
    {x y : Diagram (printedDiagramSpec S)} {P : PairWindowSpec}
    {F : Bool→RawReindexing (printedDiagramSpec S)}


inductive PrintedUpperDonor (r : Rank a) where
  | zero
  | next (t : Rank a) (h : r.1+1=t.1) (hlt : r.1<t.1)
      (p : Option (ParentSpec t))
      (hs : (printedDiagramSpec S).shape t=.successor ⟨r,hlt⟩ h p)
      (vals : List (ℕ×Bool)) (distinct : (vals.map Prod.fst).Nodup)

variable (S) in
def PrintedUpperDonor.scores {r : Rank a} (D : PrintedUpperDonor (S:=S) r) (P : PairWindowSpec)
    (k : Rank a) (z : Bool→Diagram (printedDiagramSpec S)) (b : Bool) (i : ℕ) : Prop :=
  match D with
  | .zero => True
  | .next t h _ _ _ vals _ =>
      ∀ z₀∈vals, occurrenceReadRaw P S k z (.bit b r t h z₀.1 i)=z₀.2

theorem hiddenMember_with_option
    (parts : ℕ→Set ℕ) (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈parts i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (q r : Rank a) (h : q.1+1=r.1) (hlt : q.1<r.1) (p : Option (ParentSpec r))
    (hShape : (printedDiagramSpec S).shape r=.successor ⟨q,hlt⟩ h p)
    (b : Bool) (w : (scheduleNode S r).physicalParent) (i₀ : ℕ)
    (hi₀ : (actualPairRankPosition S P k r b i₀).1=w)
    (H : Set (PrintedAlphabetName (printedDiagramSpec S) q))
    (hH : ∀ {u v}, AlphabetNameEq (printedDiagramSpec S) (if b then y else x) (if b then y else x) u v →
      v∈H → u∈H)
    (d : PrintedAlphabetName (printedDiagramSpec S) q) (hd : d∉H)
    (lower : List (ℕ×Bool)) (hLo : (lower.map Prod.fst).Nodup)
    (up : PrintedUpperDonor (S:=S) r)
    (hPrivate : ∀ q₀∈lower,∃ e∈(renderedPrintedOutput S hc E (if b then y else x) q
        ((F b).perm q |>.symm q₀.1)).word,e∉H)
    (Used : Finset ℕ) (part : ℕ) :
    let D := printedDiagramSpec S
    let C := printedConcreteMasterCorpus S hc tag E Q (fun r l B=>A (printedLookupKey tag r l B))
    let z := fun b=>(F b).map (if b then C y else C x)
    let X := if b then y else x
    let R := printedLiteralRestriction D r q h hlt p hShape X
    let M (i : ℕ) := printedLiteralSuccessorFields_at S hc E r q p X ((F b).perm r |>.symm i)
    ∃ i∉Used, (actualPairRankPosition S P k r b i).1=w ∧
      (∀ Z : List (PrintedAlphabetName D q), (∀ e∈Z,e∈H) → R (M i) Z=R (M i₀) Z) ∧
      (∀ z₀∈lower, occurrenceReadRaw P S k z (.bit b q r h i z₀.1)=z₀.2) ∧
      up.scores S P k z b i := by
  cases up with
  | zero =>
    obtain ⟨i,hi,hP,hKeep,hLow⟩ := terminal_hiddenMember (S:=S) (hc:=hc) (tag:=tag) (E:=E) (Q:=Q)
      (k:=k) (x:=x) (y:=y) (P:=P) (F:=F) parts A hA q r h hlt p hShape b w i₀ hi₀ H
      (fun {_ _}=>hH) d hd lower hLo hPrivate Used part
    exact ⟨i,hi,hP,hKeep,hLow,trivial⟩
  | next t ht hlt' p' h' upper hUp =>
    exact hiddenMember_with_upper (S:=S) (hc:=hc) (tag:=tag) (E:=E) (Q:=Q)
      (k:=k) (x:=x) (y:=y) (P:=P) (F:=F)
      parts A hA q r t h hlt p hShape ht hlt' p' h' b w i₀ hi₀ H
      (fun {_ _}=>hH) d hd lower upper hLo hUp hPrivate Used part

theorem existingFirstMember_trial
    (parts : ℕ→Set ℕ) (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈parts i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (R : PrintedConcretePairReadback S hc tag E Q (fun r l B=>A (printedLookupKey tag r l B)) k x y P F)
    (hT : ∀ r l (u v : PrintedRestrictionCode),u≠v→∃ n,
      A (printedLookupKey tag r (n::l) u)≠A (printedLookupKey tag r (n::l) v))
    (hP : Prefix (printedDiagramSpec S) k.1 x y)
    (r : Rank a) (hr : r.1=k.1+1) (hlt : k.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨k,hlt⟩ hr.symm p)
    (b : Bool) (hb : P.privatePart b=true) (w : (scheduleNode S r).physicalParent) (i₀ : ℕ)
    (hi₀ : (actualPairRankPosition S P k r b i₀).1=w)
    (lower : List (ℕ×Bool)) (hLo : (lower.map Prod.fst).Nodup)
    (hFree : ∀ j∈lower,¬ P.splitCommonRaw S k b j.1)
    (up : PrintedUpperDonor (S:=S) r) (Used : Finset ℕ) (part : ℕ) :
    let C := printedConcreteMasterCorpus S hc tag E Q (fun r l B=>A (printedLookupKey tag r l B))
    let z := fun b=>(F b).map (if b then C y else C x)
    ∃ i∉Used, P.firstClassKey S k r hr b i=P.firstClassKey S k r hr b i₀ ∧
      (∀ j∈lower, occurrenceReadRaw P S k z (.bit b k r hr.symm i j.1)=j.2) ∧
      up.scores S P k z b i := by
  let H := PrintedSharedNamesLeft (printedDiagramSpec S) (if b then y else x) (if b then x else y) k
  have hH {u v} (huv : AlphabetNameEq (printedDiagramSpec S) (if b then y else x)
      (if b then y else x) u v) (hv : v∈H) : u∈H := by
    obtain ⟨g,hg⟩ := hv
    exact ⟨g,alphabetNameEq_trans (printedDiagramSpec S) L hc huv hg⟩
  obtain ⟨d,hd⟩ := R.privateLetter b hb
  have hPrivate (j : ℕ×Bool) (hj : j∈lower) :
      ∃ e∈(renderedPrintedOutput S hc E (if b then y else x) k
          ((F b).perm k |>.symm j.1)).word,e∉H := by
    by_contra hn
    exact hFree j hj (R.splitCommon_of_sharedWord hT hP b j.1 (fun e he=>by by_contra hb; exact hn ⟨e,he,hb⟩))
  obtain ⟨i,hi,hParent,hKeep,hRead,hUpper⟩ := hiddenMember_with_option
    (S:=S) (hc:=hc) (tag:=tag) (E:=E) (Q:=Q) (k:=k) (x:=x) (y:=y) (P:=P) (F:=F)
    parts A hA k r hr.symm hlt p h b w i₀ hi₀ H (fun {_ _}=>hH) d hd lower hLo up hPrivate Used part
  exact ⟨i,hi,R.firstClass_eq_of_kept_shared_restrictions r hr hlt p h b i i₀ (hParent.trans hi₀.symm) hKeep,
    hRead,hUpper⟩

theorem existingExtraMember_trial
    (parts : ℕ→Set ℕ) (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈parts i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (R : PrintedConcretePairReadback S hc tag E Q (fun r l B=>A (printedLookupKey tag r l B)) k x y P F)
    (hT : ∀ r l (u v : PrintedRestrictionCode),u≠v→∃ n,
      A (printedLookupKey tag r (n::l) u)≠A (printedLookupKey tag r (n::l) v))
    (gap : PrintedWidthTwo (L:=L) a) (hP : Prefix (printedDiagramSpec S) k.1 x y)
    (r s : Rank a) (hr : r.1=k.1+2) (hs : s.1=k.1+1) (hlt : k.1<s.1) (p : Option (ParentSpec s))
    (h : (printedDiagramSpec S).shape s=.successor ⟨k,hlt⟩ hs.symm p)
    (hts : s.1+1=r.1) (htl : s.1<r.1) (p' : Option (ParentSpec r))
    (h' : (printedDiagramSpec S).shape r=.successor ⟨s,htl⟩ hts p')
    (b : Bool) (hb : P.extra b=true) (w : (scheduleNode S r).physicalParent) (i₀ : ℕ)
    (hi₀ : (actualPairRankPosition S P k r b i₀).1=w)
    (lower : List (ℕ×Bool)) (hLo : (lower.map Prod.fst).Nodup)
    (hFree : ∀ j∈lower,(P.classDigitRaw S k s hs b j.1).1.1≠.twoSided)
    (up : PrintedUpperDonor (S:=S) r) (Used : Finset ℕ) (part : ℕ) :
    let C := printedConcreteMasterCorpus S hc tag E Q (fun r l B=>A (printedLookupKey tag r l B))
    let z := fun b=>(F b).map (if b then C y else C x)
    ∃ i∉Used, P.extraClassKey S k r hr b hb i=P.extraClassKey S k r hr b hb i₀ ∧
      (∀ j∈lower, occurrenceReadRaw P S k z (.bit b s r hts i j.1)=j.2) ∧
      up.scores S P k z b i := by
  let H := printedSideNextShared (printedDiagramSpec S) s k hs.symm hlt p h x y b
  have hH {u v} (huv : AlphabetNameEq (printedDiagramSpec S) (if b then y else x)
      (if b then y else x) u v) (hv : v∈H) : u∈H := by
    cases b
    · exact printedNextSharedNamesLeft_semantic (printedDiagramSpec S) L hc s k hs.symm hlt p h x y huv hv
    · exact printedNextSharedNamesLeft_semantic (printedDiagramSpec S) L hc s k hs.symm hlt p h y x huv hv
  obtain ⟨d,hd⟩ := R.extra_properNextShared hT gap hP s hs hlt p h b hb
  have hb' := ((P.extra_exact b).mp hb).1
  have hPrivate (j : ℕ×Bool) (hj : j∈lower) :
      ∃ e∈(renderedPrintedOutput S hc E (if b then y else x) s
          ((F b).perm s |>.symm j.1)).word,e∉H := by
    by_contra hn
    exact hFree j hj ((R.firstClass_twoSided_iff_word_on_singleton hT gap hP s hs hlt p h b hb' j.1).mpr
      (fun e he=>by by_contra hb; exact hn ⟨e,he,hb⟩))
  obtain ⟨i,hi,_,hKeep,hRead,hUpper⟩ := hiddenMember_with_option
    (S:=S) (hc:=hc) (tag:=tag) (E:=E) (Q:=Q) (k:=k) (x:=x) (y:=y) (P:=P) (F:=F)
    parts A hA s r hts htl p' h' b w i₀ hi₀ H (fun {_ _}=>hH) d hd lower hLo up hPrivate Used part
  refine ⟨i,hi,(R.extraOwner_iff_original_key gap r s hr hs hlt p h hts htl p' h' b hb i i₀).mpr ?_,hRead,hUpper⟩
  funext U
  exact hKeep U.1 U.2

end PrintedConcretePairReadback
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedConcretePairReadback.existingFirstMember_trial
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedConcretePairReadback.existingExtraMember_trial
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
namespace PrintedConcretePairReadback
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
  {P : PairWindowSpec} {k : Rank a}

/-- Uniform conversion of literal finite incoming/outgoing records into the
existing-member dispatcher. The upper shape may be absent. -/
theorem memberRole_of_raw_trial
    (x : Bool→Diagram (printedDiagramSpec S)) (A : Finset (PrintedRawPairSource (a:=a)))
    (q r : Rank a) (h : q.1+1=r.1) (b : Bool) (free available : ℕ→Prop)
    (pick : Rank a→ℕ→ℕ) (raw : ℕ→ℕ) (Key : Type v) (key : ℕ→Key) (c : Key)
    (avoid : Finset ℕ) (hAllowed : ∀ n,n∉avoid→available n)
    (hRaw : ∀ i,key i=c→∃ j,raw j=i)
    (hPick : ∀ (t : Rank a) i j,(⟨b,t,i⟩ : PrintedRawPairSource)∈A →
      (⟨b,t,j⟩ : PrintedRawPairSource)∈A → pick t i=pick t j→i=j)
    (trial : ∀ (lo : List (ℕ×Bool)),(lo.map Prod.fst).Nodup →
      (∀ P∈lo, ∃ m, (⟨b,q,m⟩ : PrintedRawPairSource)∈A ∧ free m ∧ pick q m=P.1) →
      ∀ (up : PrintedUpperDonor (S:=S) r) (Used : Finset ℕ), ∃ i∉Used,key i=c ∧
        (∀ j∈lo,occurrenceReadRaw P S k x (.bit b q r h i j.1)=j.2) ∧ up.scores S P k x b i) :
    PrintedRoleTrialBase (S:=S) (P:=P) (k:=k) available
      (fun i=>printedMemberFreePort q r h b free A pick (raw i)) x := by
  intro bits _ N
  let Lo := ↥(A.filter fun d=>d.side=b ∧ d.rank=q ∧ free d.index)
  let Up := ↥(A.filter fun d=>d.side=b ∧ r.1+1=d.rank.1)
  let Lf (v : Lo) := (pick q v.1.index,bits (.inl v))
  let lo := (Finset.univ : Finset Lo).toList.map Lf
  let W := (N∪avoid).image raw
  have mf (v : Lo) : (⟨b,q,v.1.index⟩ : PrintedRawPairSource)∈A := by
    have H := Finset.mem_filter.mp v.2
    have E : (⟨b,q,v.1.index⟩ : PrintedRawPairSource)=v.1 := by
      rcases v with ⟨⟨s,t,m⟩,_⟩
      exact congrArg₂ (fun s t=>(⟨s,t,m⟩ : PrintedRawPairSource)) H.2.1.symm H.2.2.1.symm
    rw [E]
    exact H.1
  have hLo : (lo.map Prod.fst).Nodup := by
    rw [List.map_map]
    apply (Finset.nodup_toList _).map
    intro i j eq
    have E := hPick q i.1.index j.1.index (mf i) (mf j) eq
    obtain ⟨⟨b₀,q₀,i⟩,hi⟩ := i
    obtain ⟨⟨b₁,q₁,j⟩,hj⟩ := j
    obtain ⟨_,hb₀,hq₀,_⟩ := Finset.mem_filter.mp hi
    obtain ⟨_,hb₁,hq₁,_⟩ := Finset.mem_filter.mp hj
    exact Subtype.ext (by cases hb₀; cases hb₁; cases hq₀; cases hq₁; cases E; rfl)
  have hFree (p : ℕ×Bool) (hp : p∈lo) : ∃ m, (⟨b,q,m⟩ : PrintedRawPairSource)∈A ∧ free m ∧ pick q m=p.1 := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    exact ⟨i.1.index,mf i,(Finset.mem_filter.mp i.2).2.2.2,rfl⟩
  have finishLower (i : ℕ) (v : Lo) (hi : ∀ j∈lo,occurrenceReadRaw P S k x (.bit b q r h (raw i) j.1)=j.2) :
      ((printedMemberFreePort q r h b free A pick (raw i)) (.inl v)).value S P k x=bits (.inl v) :=
    hi (Lf v) (List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ v)))
  by_cases hlt : r.1+1<a
  · let t : Rank a := ⟨r.1+1,hlt⟩
    obtain ⟨p,hlt',hShape⟩ := shape_at_successor (q:=r) (r:=t) rfl ((printedDiagramSpec S).shape t)
    let Uf (v : Up) := (pick t v.1.index,bits (.inr v))
    let top := (Finset.univ : Finset Up).toList.map Uf
    have rk (v : Up) : v.1.rank=t := Subtype.ext ((Finset.mem_filter.mp v.2).2.2.symm)
    have mu (v : Up) : (⟨b,t,v.1.index⟩ : PrintedRawPairSource)∈A := by
      have H := Finset.mem_filter.mp v.2
      have ht := rk v
      have E : (⟨b,t,v.1.index⟩ : PrintedRawPairSource)=v.1 := by
        rcases v with ⟨⟨b',t',m⟩,_⟩
        exact congrArg₂ (fun s r=>(⟨s,r,m⟩ : PrintedRawPairSource)) H.2.1.symm ht.symm
      rw [E]
      exact H.1
    have hTop : (top.map Prod.fst).Nodup := by
      rw [List.map_map]
      apply (Finset.nodup_toList _).map
      intro i j eq
      have E := hPick t i.1.index j.1.index (mu i) (mu j) eq
      have Ri := rk i
      have Rj := rk j
      obtain ⟨⟨b₀,q₀,i⟩,hi⟩ := i
      obtain ⟨⟨b₁,q₁,j⟩,hj⟩ := j
      have hb₀ := (Finset.mem_filter.mp hi).2.1
      have hb₁ := (Finset.mem_filter.mp hj).2.1
      change b₀=b at hb₀
      change b₁=b at hb₁
      change q₀=t at Ri
      change q₁=t at Rj
      change i=j at E
      subst b₀; subst b₁; subst q₀; subst q₁; subst i
      rfl
    obtain ⟨j,hj,hK,hRead,htop⟩ := trial lo hLo hFree (.next t rfl hlt' p hShape top hTop) W
    obtain ⟨i,hi⟩ := hRaw j hK
    have ha : i∉N∪avoid := fun H=>hj (hi ▸ Finset.mem_image_of_mem raw H)
    refine ⟨i,hAllowed i (fun H=>ha (Finset.mem_union_right _ H)),fun H=>ha (Finset.mem_union_left _ H),?_⟩
    intro v
    cases v with
    | inl v => exact finishLower i v (by rwa [hi])
    | inr v =>
      have H := htop (Uf v) (List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ v)))
      dsimp only [PrintedUpperDonor.scores,Uf] at H
      rw [←hi] at H
      have W (s : Rank a) (h' : r.1+1=s.1) (e : s=t) :
          occurrenceReadRaw P S k x (.bit b r s h' (pick s v.1.index) (raw i))=bits (.inr v) := by
        subst s
        exact H
      exact W v.1.rank _ (rk v)
  · obtain ⟨j,hj,hK,hRead,_⟩ := trial lo hLo hFree .zero W
    obtain ⟨i,hi⟩ := hRaw j hK
    have ha : i∉N∪avoid := fun H=>hj (hi ▸ Finset.mem_image_of_mem raw H)
    refine ⟨i,hAllowed i (fun H=>ha (Finset.mem_union_right _ H)),fun H=>ha (Finset.mem_union_left _ H),?_⟩
    intro v
    cases v with
    | inl v => exact finishLower i v (by rwa [hi])
    | inr v => exact (hlt (((Finset.mem_filter.mp v.2).2.2).trans_lt v.1.rank.2)).elim

end PrintedConcretePairReadback
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedConcretePairReadback.memberRole_of_raw_trial
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
namespace PrintedConcretePairReadback
variable {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
  {P : PairWindowSpec} {k : Rank a}


theorem printedRawFirstMemberSlot_on_key
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k r : Rank a)
    (hr : r.1=k.1+1) (b : Bool) (w : (scheduleNode S r).physicalParent)
    (K : ActiveClassKind P.occurs b) (hb : (!(P.privatePart b))=false)
    (c : ℕ) (i : ℕ)
    (H : P.firstClassKey S k r hr b i=((scheduleNode S r).physicalParentCode w,K.1,c)) :
    ∃ n, printedRawFirstMemberSlot S P k r hr b w K hb c n=i := by
  let E := actualPairRankPosition S P k r b
  let D := printedChildAtFirst P k r b hr
  rcases hM : P.classDigitRaw S k r hr b i with ⟨K',c',m⟩
  have hw : (E i).1=w := (scheduleNode S r).physicalParentCode.injective (congrArg Prod.fst H)
  have Hs : (K'.1,c')=(K.1,c) := by
    have G := congrArg Prod.snd H
    change firstSuccessorClassOwner (P.classDigitRaw S k r hr b i)=(K.1,c) at G
    rwa [hM] at G
  have hk : K'=K := Subtype.ext (congrArg Prod.fst Hs)
  have hc : c'=c := congrArg Prod.snd Hs
  subst K'
  subst c'
  obtain ⟨n,hn⟩ := (classMemberRaw K.1 (fun t=> !(P.privatePart t)) b K.2.2 hb).surjective m
  refine ⟨n,E.injective ?_⟩
  change E (E.symm (w,D.symm ⟨K,c,classMemberRaw K.1 (fun t=> !(P.privatePart t)) b K.2.2 hb n⟩))=E i
  rw [Equiv.apply_symm_apply,hn,←hw]
  exact Prod.ext rfl (D.symm_apply_eq.mpr hM.symm)

theorem printedRawExtraMemberSlot_on_key
    (S : PrintedSchedule L a) (P : PairWindowSpec) (k r : Rank a)
    (hr : r.1=k.1+2) (b : Bool) (hb : P.extra b=true)
    (w : (scheduleNode S r).physicalParent) (c i : ℕ)
    (H : P.extraClassKey S k r hr b hb i=((scheduleNode S r).physicalParentCode w,c)) :
    ∃ n, printedRawExtraMemberSlot S P k r hr b hb w c n=i := by
  let E := actualPairRankPosition S P k r b
  let D := printedChildAtExtra P k r b hr hb
  have hw : (E i).1=w := (scheduleNode S r).physicalParentCode.injective (congrArg Prod.fst H)
  have hc : (D (E i).2).1=c := congrArg Prod.snd H
  refine ⟨(D (E i).2).2,E.injective ?_⟩
  change E (E.symm (w,D.symm (c,(D (E i).2).2)))=E i
  rw [Equiv.apply_symm_apply,←hw,←hc,Prod.eta,Equiv.symm_apply_apply]

theorem literalExistingClassTrials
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
    (B : TypedPairFinitePackets a) (U : Set (P.ExactPairChart S k)) :
    let C := printedConcreteMasterCorpus S hc tag E Q (fun r l B=>score (printedLookupKey tag r l B))
    ∀ D : PrintedPairedChronologicalBlueprint S P k (fun b=>(F b).map (if b then C y else C x)) B U,
      D.LiteralExistingClassTrials := by
  intro C T
  constructor
  · intro n G r hr b hb J A
    let w := T.sourceParent G b r J
    let i₀ := T.sourceIndex G b r J
    let d := (G.packet.firstMembers b ((scheduleNode S r).physicalParentCode w) A.K.1 A.iC).domain
    let key := P.firstClassKey S k r hr.symm b
    let c := ((scheduleNode S r).physicalParentCode w,A.K.1,A.iC)
    obtain ⟨p,hlt,hShape⟩ := shape_at_successor hr ((printedDiagramSpec S).shape r)
    have hb' : P.privatePart b=true := by
      cases he : P.privatePart b with
      | false => rw [he] at hb; contradiction
      | true => rfl
    apply memberRole_of_raw_trial _ _ k r hr b _ _ _ _ PrintedFirstClassKey key c d (fun _ h=>h)
      (printedRawFirstMemberSlot_on_key S P k r hr.symm b w A.K hb A.iC)
    · intro s i j hi hj H
      have e₁ := G.picked_perm_eq (fun _ _ _=>rfl) b s i hi
      have e₂ := G.picked_perm_eq (fun _ _ _=>rfl) b s j hj
      rw [H,e₂] at e₁
      exact e₁.symm
    · intro lo hn hPort up Used
      have hFree (j : ℕ×Bool) (hj : j∈lo) : ¬P.splitCommonRaw S k b j.1 := by
        obtain ⟨m,hm,hFree,hj'⟩ := hPort j hj
        rw [←hj']
        intro hS
        have H := (G.packet.splitCommon_iff P S k b (G.pick b k m)).mpr hS
        rw [G.picked_perm_eq (fun _ _ _=>rfl) b k m hm] at H
        exact hFree H
      obtain ⟨i,hi,hKey,hRead,hUp⟩ :=
        R.existingFirstMember_trial parts score hA hT hP r hr.symm hlt p hShape b hb' w i₀ rfl lo hn hFree up Used 0
      exact ⟨i,hi,hKey.trans A.sourceKey,hRead,hUp⟩
  · intro n G q r hq hr h b hb J A
    let w := T.sourceParent G b r J
    let i₀ := T.sourceIndex G b r J
    let d := (G.packet.extraMembers b ((scheduleNode S r).physicalParentCode w) A.iC).domain
    let key := P.extraClassKey S k r hr b hb
    let c := ((scheduleNode S r).physicalParentCode w,A.iC)
    obtain ⟨p,hlt,hShape⟩ := shape_at_successor hq.symm ((printedDiagramSpec S).shape q)
    obtain ⟨p',hlt',hShape'⟩ := shape_at_successor h ((printedDiagramSpec S).shape r)
    apply memberRole_of_raw_trial _ _ q r h b _ _ _ _ PrintedExtraClassKey key c d (fun _ h=>h)
      (printedRawExtraMemberSlot_on_key S P k r hr b hb w A.iC)
    · intro s i j hi hj H
      have e₁ := G.picked_perm_eq (fun _ _ _=>rfl) b s i hi
      have e₂ := G.picked_perm_eq (fun _ _ _=>rfl) b s j hj
      rw [H,e₂] at e₁
      exact e₁.symm
    · intro lo hn hPort up Used
      have hFree (j : ℕ×Bool) (hj : j∈lo) : (P.classDigitRaw S k q hq b j.1).1.1≠.twoSided := by
        obtain ⟨m,hm,hFree,hj'⟩ := hPort j hj
        rw [←hj']
        intro hS
        have H := congrArg (fun d : FirstSuccessorChildDigit P.occurs (fun s=> !(P.privatePart s)) b => d.1.1)
          (G.packet.first_read P S k q hq b (G.pick b q m))
        rw [G.picked_perm_eq (fun _ _ _=>rfl) b q m hm] at H
        exact hFree (H.trans hS)
      obtain ⟨i,hi,hKey,hRead,hUp⟩ :=
        R.existingExtraMember_trial parts score hA hT gap hP r q hr hq hlt p hShape h hlt' p' hShape'
          b hb w i₀ rfl lo hn hFree up Used 0
      exact ⟨i,hi,hKey.trans A.sourceKey,hRead,hUp⟩

end PrintedConcretePairReadback
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedConcretePairReadback.literalExistingClassTrials
