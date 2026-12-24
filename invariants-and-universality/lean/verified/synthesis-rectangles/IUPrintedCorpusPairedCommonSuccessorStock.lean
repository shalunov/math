import IUPrintedCorpusNewClassDonorsStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

/-- A single real lookup experiment serves multiple sides. Identical
symbolic owners are collapsed only after checking their requested bits. -/
theorem printedLookup_compatible_offset_packet (parts : ℕ→Set ℕ) (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈parts i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (P : PrintedTrialPattern) (hMoving : ∀ p∈P, ∃ c, Sum.inr c∈p.1)
    (hCompat : ∀ p∈P, ∀ q∈P, p.1=q.1 → p.2=q.2)
    (i k : ℕ) :
    ∃ n∈parts i, k≤n ∧ ∀ p∈P, A (printedTrialEval n p.1)=p.2 := by
  let Q := P.toFinset.toList
  have hQ : Q.Nodup := Finset.nodup_toList _
  have hMem (p : PrintedTrialString×Bool) : p∈Q ↔ p∈P :=
    Finset.mem_toList.trans List.mem_toFinset
  have hLegal : PrintedTrialLegal Q := by
    apply (printedTrialLegal_iff_distinct_templates Q).mpr
    refine ⟨fun p hp=>hMoving p ((hMem p).mp hp),?_⟩
    refine List.Nodup.map_on (fun p hp q hq he=>?_ ) hQ
    exact Prod.ext he (hCompat _ ((hMem p).mp hp) _ ((hMem q).mp hq) he)
  obtain ⟨n,hn,hn',hR⟩ := hA i Q k hLegal
  exact ⟨n,hn,hn',fun p hp=>hR p ((hMem p).mpr hp)⟩

/-- All finite upper records can be read on a single paired word.
A collision after retaining only this word is exactly a genuine
upper-class identification on the full shared alphabet. -/
theorem printedSharedSideKey_make_finite_detector {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (t r : Rank a) (hs : r.1+1=t.1) (hlt : r.1<t.1) (p : Option (ParentSpec t))
    (h : (printedDiagramSpec S).shape t=.successor ⟨r,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S))
    (fixed : PrintedPairedFiniteWord (printedDiagramSpec S) x y r)
    (high : List (Bool×ℕ)) :
    let K := printedSharedSideKey S hc E t r hs hlt p h x y
    ∃ more : PrintedPairedFiniteWord (printedDiagramSpec S) x y r,
      ∀ i∈high, ∀ j∈high, K i (fixed.append more)=K j (fixed.append more) ↔ K i=K j := by
  let K := printedSharedSideKey S hc E t r hs hlt p h x y
  let tests := (high.flatMap (fun i=>high.map (fun j=>(i,j)))).filter (fun q=>decide (K q.1≠K q.2))
  have hTest (q : (Bool×ℕ)×(Bool×ℕ)) (hq : q∈tests) : K q.1≠K q.2 :=
    of_decide_eq_true (List.mem_filter.mp hq).2
  obtain ⟨W,hW⟩ := printedSharedSideKey_finite_joint_separation S hc E t r hs hlt p h x y tests hTest fixed
  refine ⟨W,fun i hi j hj=>⟨fun eq=>?_,fun eq=>congrFun eq _⟩⟩
  by_contra hn
  have h := hW (i,j) (List.mem_filter.mpr
    ⟨List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨j,hj,rfl⟩⟩,decide_eq_true hn⟩)
  exact h eq

def printedPairedFiniteWord_map_markers {a : Ordinal.{u}} (D : DiagramSpec a)
    {r s : Rank a} (x y : Diagram D) (mark : printedAllowsMarker D r s)
    (U : PrintedPairedFiniteWord D x y s) :
    PrintedPairedFiniteWord D x y r :=
  ⟨(U.1.1.map (PrintedAlphabetName.marker mark),U.1.2.map (PrintedAlphabetName.marker mark)),
    (List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
      (U.2.imp (fun e f h=> (alphabetNameEq_marker_iff D x y mark mark e f).mpr h))))⟩

def printedPairedFiniteWord_concat {a : Ordinal.{u}} (D : DiagramSpec a)
    (x y : Diagram D) (r : Rank a) : List (PrintedPairedFiniteWord D x y r) → PrintedPairedFiniteWord D x y r
  | [] => ⟨([],[]),.nil⟩
  | u::U => u.append (printedPairedFiniteWord_concat D x y r U)

theorem printedPairedFiniteWord_concat_contains {a : Ordinal.{u}} (D : DiagramSpec a)
    (x y : Diagram D) (r : Rank a) (words : List (PrintedPairedFiniteWord D x y r))
    (u : PrintedPairedFiniteWord D x y r) (hu : u∈words) :
    u.1.1 ⊆ (printedPairedFiniteWord_concat D x y r words).1.1 ∧
      u.1.2 ⊆ (printedPairedFiniteWord_concat D x y r words).1.2 := by
  induction words with
  | nil => contradiction
  | cons v V ih =>
    rcases List.mem_cons.mp hu with rfl|hu
    · exact ⟨fun _ he=>List.mem_append_left _ he,fun _ he=>List.mem_append_left _ he⟩
    · exact ⟨fun _ he=>List.mem_append_right _ ((ih hu).1 he),fun _ he=>List.mem_append_right _ ((ih hu).2 he)⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedLookup_compatible_offset_packet
#print axioms InvariantsUniversality.Chapter4.Interval.printedSharedSideKey_make_finite_detector
#print axioms InvariantsUniversality.Chapter4.Interval.printedPairedFiniteWord_concat_contains

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem printedSharedNamesLeft_word_mate {a : Ordinal.{u}} (D : DiagramSpec a)
    (x y : Diagram D) (r : Rank a) (W : List (PrintedAlphabetName D r))
    (hW : ∀ e∈W,e∈PrintedSharedNamesLeft D x y r) :
    ∃ V, List.Forall₂ (AlphabetNameEq D x y) W V := by
  induction W with
  | nil => exact ⟨[],.nil⟩
  | cons e W ih =>
    obtain ⟨f,hf⟩ := hW e (List.mem_cons_self ..)
    obtain ⟨V,hV⟩ := ih (fun e he=>hW _ (List.mem_cons_of_mem _ he))
    exact ⟨f::V,.cons hf hV⟩

theorem printedPairedOrdinary_make_marker_probe {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (r s : Rank a) (x y : Diagram (printedDiagramSpec S))
    (mark : printedAllowsMarker (printedDiagramSpec S) r s)
    (lower : List ℕ)
    (hCommon : ∀ i∈lower, ∀ e∈(renderedPrintedOutput S hc E x s i).word,
      e∈PrintedSharedNamesLeft (printedDiagramSpec S) x y s) :
    ∃ W : PrintedPairedFiniteWord (printedDiagramSpec S) x y r,
      ∀ i∈lower, ∀ e∈(renderedPrintedOutput S hc E x s i).word, PrintedAlphabetName.marker mark e∈W.1.1 := by
  let D := printedDiagramSpec S
  let w := lower.flatMap (fun i=>(renderedPrintedOutput S hc E x s i).word)
  have he (e : PrintedAlphabetName D s) (he : e∈w) : e∈PrintedSharedNamesLeft D x y s := by
    obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp he
    exact hCommon i hi e he
  obtain ⟨v,hv⟩ := printedSharedNamesLeft_word_mate D x y s w he
  refine ⟨printedPairedFiniteWord_map_markers D x y mark ⟨(w,v),hv⟩,?_⟩
  intro i hi e he
  exact List.mem_map_of_mem (List.mem_flatMap.mpr ⟨i,hi,he⟩)

set_option maxHeartbeats 2200000 in
theorem printedPairedOrdinary_normalized_upper_detector {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (t r : Rank a) (hs : r.1+1=t.1) (hlt : r.1<t.1) (p : Option (ParentSpec t))
    (h : (printedDiagramSpec S).shape t=.successor ⟨r,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S))
    (fixed : PrintedPairedFiniteWord (printedDiagramSpec S) x y r) (high : List (Bool×ℕ)) :
    let D := printedDiagramSpec S
    let z := fun b : Bool => if b then y else x
    let K := printedSharedSideKey S hc E t r hs hlt p h x y
    ∃ (more : PrintedPairedFiniteWord D x y r) (W : Bool→List ℕ),
      (∀ b j, j∈W b → firstAlphabetOccurrence D L hc (E.read r) (z b) j=j) ∧
      (∀ b, List.Forall₂ (AlphabetNameEq D (z b) (z b))
        (if b then (fixed.append more).1.2 else (fixed.append more).1.1) ((W b).map (E.read r))) ∧
      (∀ i∈high, ∀ j∈high,
        printedLiteralRestriction D t r hs hlt p h (z i.1)
          (printedLiteralSuccessorFields_at S hc E t r p (z i.1) i.2) ((W i.1).map (E.read r)) =
        printedLiteralRestriction D t r hs hlt p h (z j.1)
          (printedLiteralSuccessorFields_at S hc E t r p (z j.1) j.2) ((W j.1).map (E.read r)) →
        K i=K j) := by
  let D := printedDiagramSpec S
  let z := fun b : Bool => if b then y else x
  let K := printedSharedSideKey S hc E t r hs hlt p h x y
  obtain ⟨more,hSep⟩ := printedSharedSideKey_make_finite_detector S hc E t r hs hlt p h x y fixed high
  let Z := fixed.append more
  let word := fun b : Bool => if b then Z.1.2 else Z.1.1
  let W := fun b => printedCanonicalTestNumbers D L hc E (z b) (word b)
  have hNorm (b : Bool) := printedCanonicalTestNumbers_spec D L hc E (z b) (word b)
  refine ⟨more,W,fun b=>(hNorm b).1,fun b=>(hNorm b).2,?_⟩
  intro i hi j hj he
  have reflect (i : Bool×ℕ) : K i Z=
      printedLiteralRestriction D t r hs hlt p h (z i.1)
        (printedLiteralSuccessorFields_at S hc E t r p (z i.1) i.2) ((W i.1).map (E.read r)) := by
    have H := printedLiteralRestriction_semantic D L hc t r hs hlt p h
      ((prefixEquivalence L hc D t.1).refl (z i.1))
      (printedLiteralFieldsCorrespond_refl D L hc (z i.1)
        (printedLiteralSuccessorFields_at S hc E t r p (z i.1) i.2)) (hNorm i.1).2
    rcases i with ⟨b,k⟩
    cases b <;> exact H
  exact (hSep i hi j hj).mp ((reflect i).trans (he.trans (reflect j).symm))

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedPairedOrdinary_normalized_upper_detector

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

set_option maxHeartbeats 3200000 in
theorem printedPairedOrdinary_register_compatible {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (r s t : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1)
    (p : Option (ParentSpec r)) (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (hts : r.1+1=t.1) (htl : r.1<t.1) (p' : Option (ParentSpec t))
    (ht : (printedDiagramSpec S).shape t=.successor ⟨r,htl⟩ hts p')
    (x y : Diagram (printedDiagramSpec S)) (parents : Bool→ℕ)
    (lower upperL upperR : List (ℕ×Bool))
    (hCommon : ∀ q∈lower, ∀ e∈(renderedPrintedOutput S hc E x s q.1).word,
      e∈PrintedSharedNamesLeft (printedDiagramSpec S) x y s)
    (hLow : (lower.map Prod.fst).Nodup)
    (hParent : let z := fun b : Bool => if b then y else x
      (printedCatalogueParentData S hc E r p (z false) (parents false)).2.length=
        (printedCatalogueParentData S hc E r p (z true) (parents true)).2.length)
    (hUp : let K := printedSharedSideKey S hc E t r hts htl p' ht x y
      let u := (upperL.map (fun q=>((false,q.1),q.2)))++(upperR.map (fun q=>((true,q.1),q.2)))
      ∀ i∈u, ∀ j∈u, K i.1=K j.1 → i.2=j.2) :
    let D := printedDiagramSpec S
    let z := fun b : Bool => if b then y else x
    ∃ W : Bool→List ℕ, (∀ b j, j∈W b → firstAlphabetOccurrence D L hc (E.read r) (z b) j=j) ∧
      List.Forall₂ (AlphabetNameEq D x y) ((W false).map (E.read r)) ((W true).map (E.read r)) ∧
      let Bₓ := printedRetunedClassBank S hc tag E r s t hs hlt p h hts htl p' ht x
        (parents false) (0,W false,[]) lower upperL
      let Bᵧ := printedRetunedClassBank S hc tag E r s t hs hlt p h hts htl p' ht y
        (parents true) (0,W true,[]) [] upperR
      (∀ v∈Bₓ++Bᵧ,∃ c, Sum.inr c∈v.1) ∧
      (∀ u∈Bₓ++Bᵧ,∀ v∈Bₓ++Bᵧ,u.1=v.1→u.2=v.2) := by
  let D := printedDiagramSpec S
  let z := fun b : Bool => if b then y else x
  let P := fun b => printedCatalogueParentData S hc E r p (z b) (parents b)
  let K := printedSharedSideKey S hc E t r hts htl p' ht x y
  let u := (upperL.map (fun q : ℕ×Bool=>((false,q.1),q.2)))++(upperR.map (fun q=>((true,q.1),q.2)))
  let mark : printedAllowsMarker D r s := by rw [printedAllowsMarker,h]
  obtain ⟨fixed,hMarkers⟩ := printedPairedOrdinary_make_marker_probe S hc E r s x y mark
    (lower.map Prod.fst) (fun i hi e he=>by
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hi
      exact hCommon q hq e he)
  obtain ⟨more,W,hNorm,hWord,hSep⟩ := printedPairedOrdinary_normalized_upper_detector S hc E t r hts htl p' ht
    x y fixed (u.map Prod.fst)
  let Z := fixed.append more
  have hBoth : List.Forall₂ (AlphabetNameEq D x y) ((W false).map (E.read r)) ((W true).map (E.read r)) :=
    printedForall₂_alphabet_rebase_words D L hc Z.2 (hWord false) (hWord true)
  refine ⟨W,hNorm,hBoth,?_⟩
  let body := fun b : Bool => ((0,W b,[]) : NumberedSuccessorBody)
  let L₀ := fun i=>renderedPrintedOutput S hc E x s i
  let F := printedRetunedBodyFields E r s (P false) (body false) 0
  let Rlow := fun i=>printedLiteralRestriction D r s hs hlt p h x F (L₀ i).word
  let field := fun b j=>printedLiteralSuccessorFields_at S hc E t r p' (z b) j
  let Rhigh := fun i : Bool×ℕ=>printedLiteralRestriction D t r hts htl p' ht (z i.1)
    (field i.1 i.2) ((P i.1).2++(W i.1).map (E.read r))
  let qL := fun a : ℕ×Bool=>(printedLookupVariableRestriction tag r (L₀ a.1).label (Rlow a.1),a.2)
  let qU := fun a : (Bool×ℕ)×Bool=>(printedLookupVariableLabel tag t
      (printedRetunedBodyTail (P a.1.1) (body a.1.1)) (Rhigh a.1),a.2)
  have hBanks : printedRetunedClassBank S hc tag E r s t hs hlt p h hts htl p' ht x (parents false) (body false) lower upperL ++
    printedRetunedClassBank S hc tag E r s t hs hlt p h hts htl p' ht y (parents true) (body true) [] upperR =
      lower.map qL ++ u.map qU := by
    simp only [u,printedRetunedClassBank,printedOrdinaryTrialPattern,List.map_map,Function.comp_def,List.map_append,
      List.map_nil,List.nil_append,List.append_assoc,printedRetunedBodyWord,renderPrintedSuccessor,
      body,List.flatMap_nil,List.append_nil]
    rfl
  dsimp only
  rw [hBanks]
  constructor
  · intro v hv
    refine ⟨0,?_⟩
    rcases List.mem_append.mp hv with hh|hh
    · obtain ⟨q,_,rfl⟩ := List.mem_map.mp hh
      simp [qL,printedLookupVariableRestriction]
    · obtain ⟨q,_,rfl⟩ := List.mem_map.mp hh
      simp [qU,printedLookupVariableLabel]
  · have hD (i j : ℕ) (hi : i∈lower.map Prod.fst) (hj : j∈lower.map Prod.fst)
        (hl : (L₀ i).label=(L₀ j).label) (he : (Rlow i).2=(Rlow j).2) : i=j := by
      have hProf : printedSuccessorWordProfile D r s hs hlt p h x ((W false).map (E.read r)) (L₀ i).word =
          printedSuccessorWordProfile D r s hs hlt p h x ((W false).map (E.read r)) (L₀ j).word :=
        congrArg (fun R : List ℕ × PrintedLetterVector × PrintedLetterVector ×
          List (List ℕ × ℕ × PrintedLetterVector)=>R.2.2.1) he
      have moved (i : ℕ) : printedSuccessorWordProfile D r s hs hlt p h x Z.1.1 (L₀ i).word=
          printedSuccessorWordProfile D r s hs hlt p h x ((W false).map (E.read r)) (L₀ i).word :=
        printedSuccessorWordProfile_semantic D L hc r s hs hlt p h ((prefixEquivalence L hc D r.1).refl x)
          (hWord false) (List.forall₂_same.mpr (fun e _=>alphabetNameEq_refl D L hc x e))
      have atMarker (k : ℕ) (hk : k∈lower.map Prod.fst) (e : PrintedAlphabetName D s) (he : e∈(L₀ k).word) :
          PrintedAlphabetName.marker mark e∈Z.1.1 := List.mem_append_left _ (hMarkers k hk e he)
      have hRead := printedMarkerProbes_determine_ordered_lower_word D L hc r s hs hlt p h x Z.1.1
        (L₀ i).word (L₀ j).word mark
        (fun e he=>(List.mem_append.mp he).elim (atMarker i hi e) (atMarker j hj e))
        ((moved i).trans (hProf.trans (moved j).symm))
      exact printedRenderedOutput_identifies_slot S hc E s x i j hl hRead
    have prEq (b c : Bool) : (P b).2.length=(P c).2.length := by
      cases b <;> cases c
      · rfl
      · exact hParent
      · exact hParent.symm
      · rfl
    have keyL (i : ℕ×Bool) :
        printedTrialEval 0 (qL i).1=printedLookupKey tag r (L₀ i.1).label (0,(Rlow i.1).2) :=
      printedLookupVariableRestriction_eval tag r _ _ 0
    have keyU (i : (Bool×ℕ)×Bool) :
        printedTrialEval 0 (qU i).1=printedLookupKey tag t
          (0::printedRetunedBodyTail (P i.1.1) (body i.1.1)) (Rhigh i.1) :=
      printedLookupVariableLabel_eval tag t _ _ 0
    have inject {r₁ r₂ : Rank a} {l₁ l₂ : List ℕ} {R₁ R₂ : PrintedRestrictionCode}
        (e : printedLookupKey tag r₁ l₁ R₁=printedLookupKey tag r₂ l₂ R₂) :
        (r₁,l₁,R₁)=(r₂,l₂,R₂) := printedLookupKey_injective tag e
    intro i hi j hj he
    rcases List.mem_append.mp hi with hi|hi <;> rcases List.mem_append.mp hj with hj|hj
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hj
      have e := (keyL a).symm.trans ((congrArg (printedTrialEval 0) he).trans (keyL b))
      have e := (Prod.mk.inj (inject e)).2
      have eq := hD a.1 b.1 (List.mem_map_of_mem ha) (List.mem_map_of_mem hb)
        (Prod.mk.inj e).1 (Prod.mk.inj (Prod.mk.inj e).2).2
      have hN : lower.Nodup := List.Nodup.of_map _ hLow
      have hAB := (List.nodup_map_iff_inj_on hN).mp hLow a ha b hb eq
      exact congrArg (fun q=> (qL q).2) hAB
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hj
      have e := (keyL a).symm.trans ((congrArg (printedTrialEval 0) he).trans (keyU b))
      exact False.elim ((ne_of_lt htl) (congrArg Subtype.val (Prod.mk.inj (inject e)).1))
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hj
      have e := (keyU a).symm.trans ((congrArg (printedTrialEval 0) he).trans (keyL b))
      exact False.elim ((ne_of_lt htl) (congrArg Subtype.val (Prod.mk.inj (inject e)).1.symm))
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hj
      have e := (keyU a).symm.trans ((congrArg (printedTrialEval 0) he).trans (keyU b))
      have e := (Prod.mk.inj (Prod.mk.inj (inject e)).2).2
      have he' := congrArg (printedDropRestriction (P a.1.1).2.length) e
      change printedDropRestriction (P a.1.1).2.length (Rhigh a.1) =
        printedDropRestriction (P a.1.1).2.length (Rhigh b.1) at he'
      unfold Rhigh at he'
      conv at he' => rhs; rw [prEq a.1.1 b.1.1]
      rw [printedRestriction_drop,printedRestriction_drop] at he'
      exact hUp a ha b hb (hSep _ (List.mem_map_of_mem ha) _ (List.mem_map_of_mem hb) he')

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedPairedOrdinary_register_compatible

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

set_option maxHeartbeats 3000000 in
/-- Physical common successor donation, including both sets of upper
requests. Only genuine identifications have to agree; the concrete
keys and a common integer are built rather than postulated. -/
theorem printedActualCorpus_paired_common_successor_donor {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (parts : ℕ→Set ℕ) (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈parts i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (hT : ∀ r ℓ (R S : PrintedRestrictionCode), R≠S →
      ∃ n, A (printedLookupKey tag r (n::ℓ) R)≠A (printedLookupKey tag r (n::ℓ) S))
    (r s t : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1)
    (p : Option (ParentSpec r)) (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (hts : r.1+1=t.1) (htl : r.1<t.1) (p' : Option (ParentSpec t))
    (ht : (printedDiagramSpec S).shape t=.successor ⟨r,htl⟩ hts p')
    (x y : Diagram (printedDiagramSpec S)) (hP : Prefix (printedDiagramSpec S) r.1 x y)
    (parents : Bool→ℕ) (part : ℕ) (low upX upY : List (ℕ×Bool)) (Fx Fy : Finset ℕ)
    (hPar : let D := printedDiagramSpec S
      let T := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
      let C := printedConcreteMasterCorpus S hc tag E Q T
      ∀ q, p=some q → vertexEq D (C x) (C y) q.rank.1 (parents false) (parents true))
    (hCommon : ∀ q∈low, ∀ e∈(renderedPrintedOutput S hc E x s q.1).word,
      e∈PrintedSharedNamesLeft (printedDiagramSpec S) x y s)
    (hLow : (low.map Prod.fst).Nodup)
    (hUp : let K := printedSharedSideKey S hc E t r hts htl p' ht x y
      let u := (upX.map (fun q=>((false,q.1),q.2)))++(upY.map (fun q=>((true,q.1),q.2)))
      ∀ i∈u, ∀ j∈u, K i.1=K j.1 → i.2=j.2) :
    let D := printedDiagramSpec S
    let T := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
    let C := printedConcreteMasterCorpus S hc tag E Q T
    ∃ i∉Fx, ∃ j∉Fy,
      printedHasParent (D:=D) p (parents false) i ∧ printedHasParent (D:=D) p (parents true) j ∧
      vertexEq D (C x) (C y) r i j ∧
      (∀ q∈low, (Eq.mp (congrArg Shape.Entry h) (C x r i) : ℕ→Bool) q.1=q.2) ∧
      (∀ q∈upX, (Eq.mp (congrArg Shape.Entry ht) (C x t q.1) : ℕ→Bool) i=q.2) ∧
      (∀ q∈upY, (Eq.mp (congrArg Shape.Entry ht) (C y t q.1) : ℕ→Bool) j=q.2) := by
  let D := printedDiagramSpec S
  let T := fun r ℓ B=>A (printedLookupKey tag r ℓ B)
  let C := printedConcreteMasterCorpus S hc tag E Q T
  have hRead (a : Rank a) (ha : a.1<r.1) := (printedCorpusRankInterface_of_trials
    S hc tag E Q T hT a x y (fun b hb=>hP b (hb.trans ha))).readback
  have hParent := printedCatalogueParentData_semantic S hc E r p x y (parents false) (parents true)
    (fun q hq=>hRead q.rank.1 q.rank.2 (parents false) (parents true) (hPar q hq))
  obtain ⟨W,hW,hWords,hMoving,hCompat⟩ :=
    printedPairedOrdinary_register_compatible S hc tag E r s t hs hlt p h hts htl p' ht x y
      parents low upX upY hCommon hLow hParent.2.length_eq hUp
  let Bx : NumberedSuccessorBody := (0,W false,[])
  let By : NumberedSuccessorBody := (0,W true,[])
  let left := printedRetunedClassBank S hc tag E r s t hs hlt p h hts htl p' ht x (parents false) Bx low upX
  let right := printedRetunedClassBank S hc tag E r s t hs hlt p h hts htl p' ht y (parents true) By [] upY
  let X := Fx.image (fun i=>(printedNumberedBodyAt S hc E r s x i).1)
  let Y := Fy.image (fun j=>(printedNumberedBodyAt S hc E r s y j).1)
  obtain ⟨m,_,hF,hScore⟩ := printedLookup_compatible_offset_packet parts A hA (left++right)
    hMoving hCompat part (max (X.sup id) (Y.sup id)+1)
  have hFx (i : ℕ) (hi : i∈Fx) : (printedNumberedBodyAt S hc E r s x i).1<m := by
    have hU : (printedNumberedBodyAt S hc E r s x i).1≤X.sup id :=
      Finset.le_sup (f:=id) (Finset.mem_image_of_mem _ hi)
    omega
  have hFy (j : ℕ) (hj : j∈Fy) : (printedNumberedBodyAt S hc E r s y j).1<m := by
    have hU : (printedNumberedBodyAt S hc E r s y j).1≤Y.sup id :=
      Finset.le_sup (f:=id) (Finset.mem_image_of_mem _ hj)
    omega
  have hBx : LegalNumberedSuccessorBody D L hc s r (E.read s) (E.read r) x Bx := by
    simpa [Bx,LegalNumberedSuccessorBody,numberedLowerNames,numberedUpperNames] using hW false
  have hBy : LegalNumberedSuccessorBody D L hc s r (E.read s) (E.read r) y By := by
    simpa [By,LegalNumberedSuccessorBody,numberedLowerNames,numberedUpperNames] using hW true
  obtain ⟨i,hi,hip,hI,hL,hUx⟩ := printedActualCorpus_retuned_class_at_register S hc tag E Q A
    r s t hs hlt p h hts htl p' ht x (parents false) m Bx hBx low upX Fx hFx
    (fun q hq=>hScore _ (List.mem_append_left _ hq))
  obtain ⟨j,hj,hjp,hJ,_,hUy⟩ := printedActualCorpus_retuned_class_at_register S hc tag E Q A
    r s t hs hlt p h hts htl p' ht y (parents true) m By hBy [] upY Fy hFy
    (fun q hq=>hScore _ (List.mem_append_right _ hq))
  have hWZ : PrintedNumberedBodiesCorrespond D E x y r s
      (printedNumberedBodyAt S hc E r s x i) (printedNumberedBodyAt S hc E r s y j) := by
    rw [hI,hJ]
    refine ⟨rfl,?_ ,.nil⟩
    exact List.forall₂_map_left_iff.mp (List.forall₂_map_right_iff.mp hWords)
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
  have hEq := printedConcreteMasterCorpus_successor_reverse S hc tag E Q T r s hs hlt p h x y i j hP
    (hPrior s hlt) (hRead s hlt) hP₀ hB
  exact ⟨i,hi,j,hj,hip,hjp,hEq,hL,hUx,hUy⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedActualCorpus_paired_common_successor_donor
