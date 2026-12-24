import IUPrintedCorpusAllSplitChartsStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem printedMarkerProbes_determine_ordered_lower_word {a : Ordinal.{u}}
    (D : DiagramSpec a) (L : LadderSystem.{u}) (hc : Countable (Rank a))
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : D.shape r=.successor ⟨s,hlt⟩ hs p) (x : Diagram D)
    (W : List (PrintedAlphabetName D r)) (U V : List (PrintedAlphabetName D s))
    (mark : printedAllowsMarker D r s)
    (hMark : ∀ q∈U++V, (.marker mark q : PrintedAlphabetName D r)∈W)
    (hProf : printedSuccessorWordProfile D r s hs hlt p h x W U =
      printedSuccessorWordProfile D r s hs hlt p h x W V) :
    List.Forall₂ (AlphabetNameEq D x x) U V := by
  have eqTrace (q : PrintedAlphabetName D s) (hq : q∈U++V) :
      (U.map (fun t => if AlphabetNameEq D x x t q then (1:ℕ) else 0)) =
      (V.map (fun t => if AlphabetNameEq D x x t q then (1:ℕ) else 0)) := by
    unfold printedSuccessorWordProfile at hProf
    have hp := (List.map_inj_left.mp hProf) (.marker mark q) (hMark q hq)
    have hQ := congrArg Prod.snd hp
    exact hQ
  by_cases hz : U++V=[]
  · obtain ⟨hU,hV⟩ := List.append_eq_nil_iff.mp hz
    subst U
    subst V
    exact .nil
  · obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil (l:=U++V) hz
    have hl : U.length=V.length := by
      have he := congrArg List.length (eqTrace q hq)
      simpa only [List.length_map] using he
    apply List.forall₂_of_length_eq_of_get hl
    intro n hn hn'
    let t := U[n]
    have ht : t∈U++V := List.mem_append_left _ (List.getElem_mem hn)
    have htEq := congrArg (fun w : List ℕ=>w[n]?) (eqTrace t ht)
    simp only [List.getElem?_map,List.getElem?_eq_getElem hn,List.getElem?_eq_getElem hn',
      Option.map_some,Option.some.injEq] at htEq
    change (if AlphabetNameEq D x x t t then (1:ℕ) else 0)=
      (if AlphabetNameEq D x x V[n] t then (1:ℕ) else 0) at htEq
    have htV : AlphabetNameEq D x x V[n] t := by
      by_contra hNo
      simp [hNo,alphabetNameEq_refl D L hc x t] at htEq
    exact alphabetNameEq_symm D L hc htV

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedMarkerProbes_determine_ordered_lower_word

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

def PrintedPairedFiniteWord.append {a : Ordinal.{u}} {D : DiagramSpec a} {x y : Diagram D}
    {s : Rank a} (U V : PrintedPairedFiniteWord D x y s) : PrintedPairedFiniteWord D x y s :=
  ⟨(U.1.1++V.1.1,U.1.2++V.1.2),printedForall₂_append U.2 V.2⟩

def printedSharedSideKey {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S)) :
    (Bool×ℕ)→PrintedPairedFiniteWord (printedDiagramSpec S) x y s→PrintedRestrictionCode
  | (false,i)=>printedSharedClassKeyLeft S hc E r s hs hlt p h x y i
  | (true,i)=>printedSharedClassKeyRight S hc E r s hs hlt p h x y i

theorem printedSharedSideKey_append_cut {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S)) (i : Bool×ℕ)
    (U V : PrintedPairedFiniteWord (printedDiagramSpec S) x y s) :
    let key := printedSharedSideKey S hc E r s hs hlt p h x y i
    printedTruncateRestriction U.1.1.length (key (U.append V))=key U ∧
    printedDropRestriction U.1.1.length (key (U.append V))=key V := by
  let D := printedDiagramSpec S
  rcases i with ⟨b,j⟩
  cases b
  · exact ⟨printedRestriction_truncate D r s hs hlt p h x _ U.1.1 V.1.1,
      printedRestriction_drop D r s hs hlt p h x _ U.1.1 V.1.1⟩
  · rw [U.2.length_eq]
    exact ⟨printedRestriction_truncate D r s hs hlt p h y _ U.1.2 V.1.2,
      printedRestriction_drop D r s hs hlt p h y _ U.1.2 V.1.2⟩

theorem printedSharedSideKey_finite_joint_separation {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S))
    (tests : List ((Bool×ℕ)×(Bool×ℕ)))
    (hDistinct : ∀ pr∈tests, printedSharedSideKey S hc E r s hs hlt p h x y pr.1≠
      printedSharedSideKey S hc E r s hs hlt p h x y pr.2) :
    let D := printedDiagramSpec S
    let key := printedSharedSideKey S hc E r s hs hlt p h x y
    ∀ fixed : PrintedPairedFiniteWord D x y s,
      ∃ more : PrintedPairedFiniteWord D x y s,
        ∀ pr∈tests, key pr.1 (fixed.append more)≠key pr.2 (fixed.append more) := by
  let D := printedDiagramSpec S
  let key := printedSharedSideKey S hc E r s hs hlt p h x y
  let cut (i : Bool×ℕ) (U V : PrintedPairedFiniteWord D x y s) :=
    printedSharedSideKey_append_cut S hc E r s hs hlt p h x y i U V
  have has : ∃ W : PrintedPairedFiniteWord D x y s, ∀ pr∈tests, key pr.1 W≠key pr.2 W := by
    induction tests with
    | nil => exact ⟨⟨([],[]),.nil⟩,by simp⟩
    | cons pr tail ih =>
      have hNe := hDistinct pr (List.mem_cons_self ..)
      obtain ⟨U,hU⟩ : ∃ U : PrintedPairedFiniteWord D x y s,key pr.1 U≠key pr.2 U := by
        by_contra hn
        apply hNe
        exact funext (fun t=>by by_contra hbad; exact hn ⟨t,hbad⟩)
      obtain ⟨V,hV⟩ := ih (fun q hq=>hDistinct q (List.mem_cons_of_mem _ hq))
      refine ⟨U.append V,?_⟩
      intro q hq he
      rcases List.mem_cons.mp hq with rfl|ht
      · exact hU ((cut q.1 U V).1.symm.trans
          ((congrArg (printedTruncateRestriction U.1.1.length) he).trans (cut q.2 U V).1))
      · exact hV q ht ((cut q.1 U V).2.symm.trans
          ((congrArg (printedDropRestriction U.1.1.length) he).trans (cut q.2 U V).2))
  obtain ⟨more,hMore⟩ := has
  change ∀ fixed : PrintedPairedFiniteWord D x y s, ∃ more : PrintedPairedFiniteWord D x y s,
    ∀ pr∈tests, key pr.1 (fixed.append more)≠key pr.2 (fixed.append more)
  intro fixed
  refine ⟨more,fun pr hp he=>hMore pr hp ?_⟩
  exact (cut pr.1 fixed more).2.symm.trans
    ((congrArg (printedDropRestriction fixed.1.1.length) he).trans (cut pr.2 fixed more).2)

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedSharedSideKey_finite_joint_separation

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

set_option maxHeartbeats 2000000 in
theorem printedOrdinaryTrial_prepare_all_ports {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (s r t : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1)
    (p : Option (ParentSpec r)) (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (hts : r.1+1=t.1) (htl : r.1<t.1)
    (p' : Option (ParentSpec t)) (ht : (printedDiagramSpec S).shape t=.successor ⟨r,htl⟩ hts p')
    (x : Diagram (printedDiagramSpec S)) (parent : ℕ)
    (low high : List ℕ) (hLow : low.Nodup) (hHigh : high.Nodup) :
    let D := printedDiagramSpec S
    let P := printedCatalogueParentData S hc E r p x parent
    ∃ W : List ℕ, (∀ j∈W, firstAlphabetOccurrence D L hc (E.read r) x j=j) ∧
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
  let probe : List (PrintedAlphabetName D r) := low.flatMap (fun i=>(lower i).word.map (fun e=>PrintedAlphabetName.marker mark e))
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
  refine ⟨W,hW,?_ ,?_⟩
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

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedOrdinaryTrial_prepare_all_ports

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

def printedLookupVariableRestriction {a : Ordinal.{u}} (tag : Rank a↪ℕ) (r : Rank a)
    (label : List ℕ) (R : PrintedRestrictionCode) : PrintedTrialString :=
  ((printedLookupFrames [[tag r],label] ++ [(printedLookupRestriction R).length,1]).map Sum.inl) ++
  Sum.inr 0 :: (printedLookupFrames [R.2.1,printedLookupVector R.2.2.1,
    printedLookupVector R.2.2.2.1,printedLookupTriples R.2.2.2.2]).map Sum.inl

theorem printedLookupVariableRestriction_eval {a : Ordinal.{u}} (tag : Rank a↪ℕ) (r : Rank a)
    (label : List ℕ) (R : PrintedRestrictionCode) (n : ℕ) :
    printedTrialEval n (printedLookupVariableRestriction tag r label R) =
      printedLookupKey tag r label (n,R.2) := by
  simp [printedTrialEval,printedLookupVariableRestriction,printedLookupKey,printedLookupFrames,printedLookupFrame,
    printedLookupRestriction,List.map_map,Function.comp_def,List.append_assoc]

def printedOrdinaryTrialPattern {a : Ordinal.{u}} (tag : Rank a↪ℕ) (r t : Rank a) (ℓ : List ℕ)
    (incoming : List ((List ℕ × PrintedRestrictionCode) × Bool))
    (outgoing : List (PrintedRestrictionCode × Bool)) : PrintedTrialPattern :=
  incoming.map (fun q=>(printedLookupVariableRestriction tag r q.1.1 q.1.2,q.2)) ++
    outgoing.map (fun q=>(printedLookupVariableLabel tag t ℓ q.1,q.2))

/-- The two changing integer positions are compiled into the same
finite lookup experiment. Lower keys are distinct by their labels
and fixed restriction suffix; upper keys by their fixed restriction.
The different rank headers preclude any mixed collision. -/
theorem printedOrdinaryTrialPattern_legal {a : Ordinal.{u}} (tag : Rank a↪ℕ)
    (r t : Rank a) (hrt : r≠t) (ℓ : List ℕ)
    (incoming : List ((List ℕ × PrintedRestrictionCode) × Bool))
    (outgoing : List (PrintedRestrictionCode × Bool))
    (hLower : (incoming.map (fun q=>(q.1.1,q.1.2.2))).Nodup)
    (hUpper : (outgoing.map Prod.fst).Nodup) :
    PrintedTrialLegal (printedOrdinaryTrialPattern tag r t ℓ incoming outgoing) := by
  constructor
  · intro q hq
    rcases List.mem_append.mp hq with hq|hq
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp hq
      exact ⟨0,by simp [printedLookupVariableRestriction]⟩
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp hq
      exact ⟨0,by simp [printedLookupVariableLabel]⟩
  · refine ⟨0,fun n _=>?_⟩
    simp only [printedOrdinaryTrialPattern,List.map_append,List.map_map,Function.comp_def,
      printedLookupVariableRestriction_eval,printedLookupVariableLabel_eval]
    refine List.nodup_append.mpr ⟨?_,?_,?_⟩
    · have hi : Injective (fun q : List ℕ × (List ℕ × PrintedLetterVector × PrintedLetterVector ×
          List (List ℕ × ℕ × PrintedLetterVector)) => printedLookupKey tag r q.1 (n,q.2)) := by
        intro u v he
        have h : (r,u.1,(n,u.2))=(r,v.1,(n,v.2)) := printedLookupKey_injective tag he
        exact Prod.ext (congrArg (fun t : Rank a × List ℕ × PrintedRestrictionCode=>t.2.1) h)
          (congrArg (fun t : Rank a × List ℕ × PrintedRestrictionCode=>t.2.2.2) h)
      simpa only [List.map_map,Function.comp_def] using hLower.map hi
    · have hi : Injective (fun R : PrintedRestrictionCode=>printedLookupKey tag t (n::ℓ) R) := by
        intro A B he
        have h : (t,n::ℓ,A)=(t,n::ℓ,B) := printedLookupKey_injective tag he
        exact congrArg (fun t : Rank a × List ℕ × PrintedRestrictionCode=>t.2.2) h
      simpa only [List.map_map,Function.comp_def] using hUpper.map hi
    · intro u h₁ v h₂ huv
      obtain ⟨p,_,hP⟩ := List.mem_map.mp h₁
      obtain ⟨q,_,hQ⟩ := List.mem_map.mp h₂
      apply hrt
      have h : (r,p.1.1,(n,p.1.2.2))=(t,n::ℓ,q.1) :=
        printedLookupKey_injective tag (hP.trans (huv.trans hQ.symm))
      exact congrArg (fun t : Rank a × List ℕ × PrintedRestrictionCode=>t.1) h

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedOrdinaryTrialPattern_legal

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

set_option maxHeartbeats 1500000 in
/-- One actual finite ordinary extension, not an abstract table pass:
install a fresh successor vertex under the fixed physical parent,
with a prescribed legal main word, simultaneously realizing the
listed incoming AND outgoing raw bits. The hypothesis is merely
the finite, structural noncollision test on the keys. -/
theorem printedActualCorpus_ordinary_successor_trial {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (parts : ℕ→Set ℕ) (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈parts i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (r s t : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1)
    (p : Option (ParentSpec r)) (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (hts : r.1+1=t.1) (htl : r.1<t.1) (p' : Option (ParentSpec t))
    (ht : (printedDiagramSpec S).shape t=.successor ⟨r,htl⟩ hts p')
    (x : Diagram (printedDiagramSpec S)) (parent part : ℕ) (W : List ℕ)
    (hW : ∀ j∈W, firstAlphabetOccurrence (printedDiagramSpec S) L hc (E.read r) x j=j)
    (lower upper : List (ℕ×Bool)) (F : Finset ℕ)
    (hKey : let D := printedDiagramSpec S
      let P := printedCatalogueParentData S hc E r p x parent
      let word := P.2++W.map (E.read r)
      ((lower.map (fun q=>
        let u := renderedPrintedOutput S hc E x s q.1
        (u.label,(printedLiteralRestriction D r s hs hlt p h x (0,P.1,P.2,W.map (E.read r),[]) u.word).2))).Nodup) ∧
      ((upper.map (fun q=>printedLiteralRestriction D t r hts htl p' ht x
        (printedLiteralSuccessorFields_at S hc E t r p' x q.1) word)).Nodup)) :
    let D := printedDiagramSpec S
    let T := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
    let C := printedConcreteMasterCorpus S hc tag E Q T x
    ∃ i∉F, printedHasParent (D:=D) p parent i ∧
      (∃ m∈parts part, printedNumberedBodyAt S hc E r s x i=(m,W,[])) ∧
      (∀ q∈lower, (Eq.mp (congrArg Shape.Entry h) (C r i) : ℕ→Bool) q.1=q.2) ∧
      (∀ q∈upper, (Eq.mp (congrArg Shape.Entry ht) (C t q.1) : ℕ→Bool) i=q.2) := by
  let D := printedDiagramSpec S
  let T := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
  let C := printedConcreteMasterCorpus S hc tag E Q T x
  let P := printedCatalogueParentData S hc E r p x parent
  let W' := W.map (E.read r)
  let word := P.2++W'
  let tail := [P.1.length,P.2.length,W.length,0]++P.1
  let low := fun q : ℕ×Bool =>
    let u := renderedPrintedOutput S hc E x s q.1
    ((u.label,printedLiteralRestriction D r s hs hlt p h x (0,P.1,P.2,W',[]) u.word),q.2)
  let high := fun q : ℕ×Bool=>(printedLiteralRestriction D t r hts htl p' ht x
      (printedLiteralSuccessorFields_at S hc E t r p' x q.1) word,q.2)
  let bank := printedOrdinaryTrialPattern tag r t tail (lower.map low) (upper.map high)
  have hR : r≠t := fun e=> (ne_of_lt htl) (congrArg Subtype.val e)
  have hL : PrintedTrialLegal bank := by
    apply printedOrdinaryTrialPattern_legal tag r t hR tail
    · simpa only [low,List.map_map,Function.comp_def] using hKey.1
    · simpa only [high,List.map_map,Function.comp_def] using hKey.2
  let used := F.image (fun i=>(printedNumberedBodyAt S hc E r s x i).1)
  let k := used.sup id+1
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
    exact (not_le_of_gt (Nat.lt_add_one _)) (hk.trans hle)
  refine ⟨i,hFresh,hi,⟨m,hm,hI⟩,?_ ,?_⟩
  · intro q hq
    let z := low q
    have hMem : (printedLookupVariableRestriction tag r z.1.1 z.1.2,z.2)∈bank :=
      List.mem_append_left _ (List.mem_map_of_mem (List.mem_map_of_mem hq))
    have hScore' := hScore _ hMem
    rw [printedLookupVariableRestriction_eval] at hScore'
    change (Eq.mp (congrArg Shape.Entry h) (C r i) : ℕ→Bool) q.1=q.2
    rw [printedConcreteMasterCorpus_succ_read S hc tag E Q T r s hs hlt p h x i q.1]
    unfold printedCorpusSuccessorBit
    dsimp only
    rw [hB]
    exact hScore'
  · intro q hq
    let z := high q
    have hMem : (printedLookupVariableLabel tag t tail z.1,z.2)∈bank :=
      List.mem_append_right _ (List.mem_map_of_mem (List.mem_map_of_mem hq))
    have hScore' := hScore _ hMem
    rw [printedLookupVariableLabel_eval] at hScore'
    change (Eq.mp (congrArg Shape.Entry ht) (C t q.1) : ℕ→Bool) i=q.2
    rw [printedConcreteMasterCorpus_succ_read S hc tag E Q T t r hts htl p' ht x q.1 i]
    unfold printedCorpusSuccessorBit
    dsimp only
    rw [hLabel,hWord]
    exact hScore'

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedActualCorpus_ordinary_successor_trial

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

/-- The ordinary printed finite donor lemma. All required discrimination tests
are constructed from the actual lower and upper records, not assumed. -/
theorem printedActualCorpus_ordinary_successor_donor {L : LadderSystem.{u}} {a : Ordinal.{u}}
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
    (lower upper : List (ℕ×Bool)) (F : Finset ℕ)
    (hLower : (lower.map Prod.fst).Nodup) (hUpper : (upper.map Prod.fst).Nodup) :
    let D := printedDiagramSpec S
    let T := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
    let C := printedConcreteMasterCorpus S hc tag E Q T x
    ∃ i∉F, printedHasParent (D:=D) p parent i ∧
      (∃ (m : ℕ) (W : List ℕ), m∈parts part ∧ printedNumberedBodyAt S hc E r s x i=(m,W,[])) ∧
      (∀ q∈lower, (Eq.mp (congrArg Shape.Entry h) (C r i) : ℕ→Bool) q.1=q.2) ∧
      (∀ q∈upper, (Eq.mp (congrArg Shape.Entry ht) (C t q.1) : ℕ→Bool) i=q.2) := by
  obtain ⟨W,hW,hLow,hUp⟩ := printedOrdinaryTrial_prepare_all_ports S hc E s r t hs hlt p h
    hts htl p' ht x parent (lower.map Prod.fst) (upper.map Prod.fst) hLower hUpper
  obtain ⟨i,hi,hpar,⟨m,hm,hbody⟩,hlo,hup⟩ :=
    printedActualCorpus_ordinary_successor_trial S hc tag E Q parts A hA r s t hs hlt p h
      hts htl p' ht x parent part W hW lower upper F
      ⟨by simpa only [List.map_map,Function.comp_def] using hLow,
       by simpa only [List.map_map,Function.comp_def] using hUp⟩
  exact ⟨i,hi,hpar,⟨m,W,hm,hbody⟩,hlo,hup⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedActualCorpus_ordinary_successor_donor
