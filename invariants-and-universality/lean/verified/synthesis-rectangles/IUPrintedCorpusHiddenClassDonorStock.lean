import IUPrintedCorpusOrdinaryUpperShapesStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

def printedTrialSymbolBound (s : ℕ⊕ℕ) : ℕ :=
  s.elim (·+1) (fun _=>0)

theorem printedTrialEval_distinguishes_templates (p : PrintedTrialPattern) :
    ∃ b : ℕ, ∀ n≥b, ∀ u∈p, ∀ v∈p,
      printedTrialEval n u.1=printedTrialEval n v.1 → u.1=v.1 := by
  let C := p.flatMap (fun t=>t.1.map printedTrialSymbolBound)
  let b := C.toFinset.sup id
  refine ⟨b,fun n hn u hu v hv he=>?_⟩
  have hBound (s : ℕ⊕ℕ) (hs : s∈u.1∨s∈v.1) :
      printedTrialSymbolBound s≤n := by
    apply LE.le.trans _ hn
    apply Finset.le_sup (f:=id)
    apply List.mem_toFinset.mpr
    rcases hs with hs|hs
    · exact List.mem_flatMap.mpr ⟨u,hu,List.mem_map_of_mem hs⟩
    · exact List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem hs⟩
  let dec : ℕ→(ℕ⊕ℕ) := fun j=>if j<n then .inl j else .inr (j-n)
  have hInv (t : ℕ⊕ℕ) (ht : t∈u.1∨t∈v.1) : dec (t.elim id (n+·))=t := by
    cases t with
    | inl k =>
      have hh := hBound (Sum.inl k) ht
      change k+1≤n at hh
      simp [dec,Nat.lt_of_succ_le hh]
    | inr k =>
      simp [dec,Nat.add_comm n k]
  have hRest (z : PrintedTrialString) (hz : ∀ t∈z,t∈u.1∨t∈v.1) :
      (printedTrialEval n z).map dec=z := by
    simp only [printedTrialEval,List.map_map]
    induction z with
    | nil => rfl
    | cons q z ih =>
      rw [List.map_cons,Function.comp_apply,hInv q (hz q (List.mem_cons_self ..))]
      exact congrArg (q::·) (ih (fun t ht=>hz t (List.mem_cons_of_mem _ ht)))
  exact (hRest _ (fun t ht=>Or.inl ht)).symm.trans
    ((congrArg (List.map dec) he).trans (hRest _ (fun t ht=>Or.inr ht)))

/-- No eventual coincidence can occur between distinct finite
constant/offset strings: at a large experiment the two numeric
regions are disjoint. Thus legality can be decided at the symbolic
packet level, before choosing the common trial integer. -/
theorem printedTrialLegal_iff_distinct_templates (p : PrintedTrialPattern) :
    PrintedTrialLegal p ↔ (∀ t∈p, ∃ c, Sum.inr c∈t.1) ∧ (p.map Prod.fst).Nodup := by
  constructor
  · rintro ⟨hV,b,hb⟩
    refine ⟨hV,?_⟩
    have h : ((p.map Prod.fst).map (printedTrialEval b)).Nodup := by
      simpa only [List.map_map,Function.comp_def] using hb b le_rfl
    exact List.Nodup.of_map (printedTrialEval b) h
  · rintro ⟨hV,hN⟩
    obtain ⟨b,hb⟩ := printedTrialEval_distinguishes_templates p
    refine ⟨hV,b,fun n hn=>?_⟩
    have hInj (u : PrintedTrialString) (hu : u∈p.map Prod.fst) (v : PrintedTrialString) (hv : v∈p.map Prod.fst)
      (h : printedTrialEval n u=printedTrialEval n v) : u=v := by
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
      obtain ⟨b,hh,rfl⟩ := List.mem_map.mp hv
      exact hb n hn a ha b hh h
    simpa only [List.map_map,Function.comp_def] using List.Nodup.map_on hInj hN

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedTrialLegal_iff_distinct_templates

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

def printedTemplateFrame (l : PrintedTrialString) : PrintedTrialString :=
  Sum.inl l.length::l

def printedTemplateFrames (L : List PrintedTrialString) : PrintedTrialString :=
  L.flatMap printedTemplateFrame

def printedPlainTrialString (w : List ℕ) : PrintedTrialString :=
  w.map Sum.inl

theorem printedTrialEval_plain (n : ℕ) (s : List ℕ) :
    printedTrialEval n (printedPlainTrialString s)=s := by
  simp [printedTrialEval,printedPlainTrialString,List.map_map,Function.comp_def]

@[simp] theorem printedTrialEval_singleton (n : ℕ) (e : ℕ⊕ℕ) :
    printedTrialEval n [e]=[e.elim id (n+·)] := rfl

theorem printedTrialEval_frames (n : ℕ) (L : List PrintedTrialString) :
    printedTrialEval n (printedTemplateFrames L)=printedLookupFrames (L.map (printedTrialEval n)) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [printedTemplateFrames,printedLookupFrames,List.flatMap_cons,List.map_cons]
    change printedTrialEval n (printedTemplateFrame a++printedTemplateFrames L)=
      printedLookupFrame (printedTrialEval n a)++printedLookupFrames (L.map (printedTrialEval n))
    change (printedTemplateFrame a++printedTemplateFrames L).map _=_
    rw [List.map_append]
    change printedTrialEval n (printedTemplateFrame a)++printedTrialEval n (printedTemplateFrames L)=_
    rw [ih]
    simp [printedTemplateFrame,printedLookupFrame,printedTrialEval]

theorem printedTemplateFrames_injective : Injective printedTemplateFrames := by
  intro a b h
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons b bs => simp [printedTemplateFrames,printedTemplateFrame] at h
  | cons a as ih =>
    cases b with
    | nil => simp [printedTemplateFrames,printedTemplateFrame] at h
    | cons b bs =>
      change Sum.inl a.length::(a++printedTemplateFrames as)=
        Sum.inl b.length::(b++printedTemplateFrames bs) at h
      obtain ⟨hl,he⟩ := List.cons.inj h
      have ht := Sum.inl.inj hl
      have h₁ := congrArg (List.take a.length) he
      have h₂ := congrArg (List.drop a.length) he
      rw [List.take_left,ht,List.take_left] at h₁
      rw [List.drop_left,ht,List.drop_left] at h₂
      exact congrArg₂ List.cons h₁ (ih h₂)

theorem printedTemplateFrames_keeps {L : List PrintedTrialString} {s : PrintedTrialString}
    {e : ℕ⊕ℕ} (hₛ : s∈L) (he : e∈s) : e∈printedTemplateFrames L := by
  exact List.mem_flatMap.mpr ⟨s,hₛ,List.mem_cons_of_mem _ he⟩

abbrev PrintedRestrictionTemplate :=
  (ℕ⊕ℕ) × List ℕ × PrintedLetterVector × PrintedLetterVector × List (List ℕ × (ℕ⊕ℕ) × PrintedLetterVector)

def printedRestrictionTemplateEval (n : ℕ) (R : PrintedRestrictionTemplate) : PrintedRestrictionCode :=
  (R.1.elim id (n+·),R.2.1,R.2.2.1,R.2.2.2.1,
    R.2.2.2.2.map (fun q=>(q.1,q.2.1.elim id (n+·),q.2.2)))

def printedRestrictionTemplateTriples (L : List (List ℕ × (ℕ⊕ℕ) × PrintedLetterVector)) :
    PrintedTrialString :=
  printedTemplateFrames (L.map (fun q=>printedTemplateFrames [printedPlainTrialString q.1,
    [q.2.1],printedPlainTrialString (printedLookupVector q.2.2)]))

def printedRestrictionTemplateString (R : PrintedRestrictionTemplate) : PrintedTrialString :=
  printedTemplateFrames [[R.1],printedPlainTrialString R.2.1,
    printedPlainTrialString (printedLookupVector R.2.2.1),
    printedPlainTrialString (printedLookupVector R.2.2.2.1),
    printedRestrictionTemplateTriples R.2.2.2.2]

def printedLookupTemplate {a : Ordinal.{u}} (tag : Rank a↪ℕ) (r : Rank a)
    (label : PrintedTrialString) (R : PrintedRestrictionTemplate) : PrintedTrialString :=
  printedTemplateFrames [[Sum.inl (tag r)],label,printedRestrictionTemplateString R]

theorem printedTrialEval_restriction_template (n : ℕ) (R : PrintedRestrictionTemplate) :
    printedTrialEval n (printedRestrictionTemplateString R) =
      printedLookupRestriction (printedRestrictionTemplateEval n R) := by
  have hT : ∀ L,
      printedTrialEval n (printedRestrictionTemplateTriples L) =
      printedLookupTriples (L.map (fun q=> (q.1,q.2.1.elim id (n+·),q.2.2))) := by
    intro l
    unfold printedRestrictionTemplateTriples printedLookupTriples
    rw [printedTrialEval_frames]
    congr 1
    simp only [List.map_map]
    apply congrArg (fun f=>l.map f)
    funext q
    simp only [Function.comp_apply]
    rw [printedTrialEval_frames]
    simp only [List.map_cons,List.map_nil,printedTrialEval_plain,printedTrialEval_singleton]
  rw [printedRestrictionTemplateString,printedTrialEval_frames,printedLookupRestriction]
  simp only [printedRestrictionTemplateEval,List.map_cons,List.map_nil,printedTrialEval_plain,
    hT,printedTrialEval_singleton]

theorem printedLookupTemplate_eval {a : Ordinal.{u}} (tag : Rank a↪ℕ) (r : Rank a)
    (l : PrintedTrialString) (R : PrintedRestrictionTemplate) (n : ℕ) :
    printedTrialEval n (printedLookupTemplate tag r l R)=
      printedLookupKey tag r (printedTrialEval n l) (printedRestrictionTemplateEval n R) := by
  rw [printedLookupTemplate,printedTrialEval_frames,printedLookupKey]
  simp only [List.map_cons,List.map_nil,printedTrialEval_restriction_template,printedTrialEval_singleton,Sum.elim_inl,id_eq]

theorem printedPlainTrialString_injective : Injective printedPlainTrialString :=
  printedListMap_injective _ Sum.inl_injective

theorem printedRestrictionTemplateTriples_injective : Injective printedRestrictionTemplateTriples := by
  apply printedTemplateFrames_injective.comp
  apply printedListMap_injective
  intro p q he
  have h := printedTemplateFrames_injective he
  simp only [List.cons.injEq,and_true,eq_self] at h
  exact Prod.ext (printedPlainTrialString_injective h.1)
    (Prod.ext h.2.1 ((printedPlainTrialString_injective h.2.2) |> printedLookupVector_injective))

theorem printedRestrictionTemplateString_injective : Injective printedRestrictionTemplateString := by
  intro p q he
  have h := printedTemplateFrames_injective he
  simp only [List.cons.injEq,and_true,eq_self] at h
  exact Prod.ext h.1 (Prod.ext (printedPlainTrialString_injective h.2.1)
    (Prod.ext (printedLookupVector_injective (printedPlainTrialString_injective h.2.2.1))
      (Prod.ext (printedLookupVector_injective (printedPlainTrialString_injective h.2.2.2.1))
        (printedRestrictionTemplateTriples_injective h.2.2.2.2))))

theorem printedLookupTemplate_injective {a : Ordinal.{u}} (tag : Rank a↪ℕ) :
    Injective (fun q : Rank a × PrintedTrialString × PrintedRestrictionTemplate=>
      printedLookupTemplate tag q.1 q.2.1 q.2.2) := by
  intro p q e
  have h := printedTemplateFrames_injective e
  simp only [List.cons.injEq,and_true,eq_self] at h
  exact Prod.ext (tag.injective (Sum.inl.inj h.1))
    (Prod.ext h.2.1 (printedRestrictionTemplateString_injective h.2.2))

theorem printedLookupTemplate_hasVariable_triple {a : Ordinal.{u}} (tag : Rank a↪ℕ)
    (r : Rank a) (label : PrintedTrialString) (R : PrintedRestrictionTemplate)
    (q : List ℕ × (ℕ⊕ℕ) × PrintedLetterVector)
    (hq : q∈R.2.2.2.2) (c : ℕ) (he : q.2.1=Sum.inr c) :
    Sum.inr c∈printedLookupTemplate tag r label R := by
  apply printedTemplateFrames_keeps (s:=printedRestrictionTemplateString R) (by simp)
  apply printedTemplateFrames_keeps (s:=printedRestrictionTemplateTriples R.2.2.2.2) (by simp)
  apply printedTemplateFrames_keeps (s:=printedTemplateFrames
    [printedPlainTrialString q.1,[q.2.1],printedPlainTrialString (printedLookupVector q.2.2)])
    (by exact List.mem_map.mpr ⟨q,hq,rfl⟩)
  apply printedTemplateFrames_keeps (s:=[q.2.1]) (by simp)
  simp [he]

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedLookupTemplate_eval
#print axioms InvariantsUniversality.Chapter4.Interval.printedLookupTemplate_injective

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

abbrev PrintedSuccessorTemplateFields {a : Ordinal.{u}} (D : DiagramSpec a) (r s : Rank a) :=
  (ℕ⊕ℕ) × List ℕ × List (PrintedAlphabetName D r) × List (PrintedAlphabetName D r) ×
    List (PrintedAlphabetName D s × (ℕ⊕ℕ) × List (PrintedAlphabetName D r))

def printedSuccessorTemplateEval {a : Ordinal.{u}} {D : DiagramSpec a} {r s : Rank a}
    (n : ℕ) (F : PrintedSuccessorTemplateFields D r s) : PrintedLiteralSuccessorFields D r s :=
  (F.1.elim id (n+·),F.2.1,F.2.2.1,F.2.2.2.1,
    F.2.2.2.2.map (fun q=>(q.1,q.2.1.elim id (n+·),q.2.2)))

def printedSuccessorTemplateRestrict {a : Ordinal.{u}} (D : DiagramSpec a)
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : D.shape r=.successor ⟨s,hlt⟩ hs p) (x : Diagram D)
    (F : PrintedSuccessorTemplateFields D r s) (U : List (PrintedAlphabetName D s)) :
    PrintedRestrictionTemplate :=
  let wp := fun W=>printedSuccessorWordProfile D r s hs hlt p h x W U
  (F.1,F.2.1,wp F.2.2.1,wp F.2.2.2.1,
    (F.2.2.2.2.map (fun q=>(printedSemanticKeyPositions D x q.1 U,q.2.1,wp q.2.2))).filter
      (fun q=> !q.1.isEmpty))

theorem printedSuccessorTemplateRestrict_eval {a : Ordinal.{u}} (D : DiagramSpec a)
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : D.shape r=.successor ⟨s,hlt⟩ hs p) (x : Diagram D)
    (F : PrintedSuccessorTemplateFields D r s) (U : List (PrintedAlphabetName D s)) (n : ℕ) :
    printedRestrictionTemplateEval n (printedSuccessorTemplateRestrict D r s hs hlt p h x F U)=
      printedLiteralRestriction D r s hs hlt p h x (printedSuccessorTemplateEval n F) U := by
  simp only [printedSuccessorTemplateRestrict,printedRestrictionTemplateEval,printedLiteralRestriction,
    printedSuccessorTemplateEval]
  simp only [List.map_map,Function.comp_def,List.filter_map]

theorem printedSuccessorTemplate_visible_key {a : Ordinal.{u}} (D : DiagramSpec a)
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : D.shape r=.successor ⟨s,hlt⟩ hs p) (x : Diagram D)
    (F : PrintedSuccessorTemplateFields D r s) (U : List (PrintedAlphabetName D s))
    (q : PrintedAlphabetName D s × (ℕ⊕ℕ) × List (PrintedAlphabetName D r))
    (hq : q∈F.2.2.2.2) (hVis : printedSemanticKeyPositions D x q.1 U≠[]) :
    (printedSemanticKeyPositions D x q.1 U,q.2.1,
      printedSuccessorWordProfile D r s hs hlt p h x q.2.2 U)∈
        (printedSuccessorTemplateRestrict D r s hs hlt p h x F U).2.2.2.2 := by
  apply List.mem_filter.mpr
  exact ⟨List.mem_map_of_mem hq,by simpa using hVis⟩

def printedFixedRestrictionTemplate (R : PrintedRestrictionCode) : PrintedRestrictionTemplate :=
  (Sum.inl R.1,R.2.1,R.2.2.1,R.2.2.2.1,R.2.2.2.2.map (fun q=>(q.1,Sum.inl q.2.1,q.2.2)))

theorem printedFixedRestrictionTemplate_eval (R : PrintedRestrictionCode) (n : ℕ) :
    printedRestrictionTemplateEval n (printedFixedRestrictionTemplate R)=R := by
  cases R with | mk a b =>
    simp [printedRestrictionTemplateEval,printedFixedRestrictionTemplate,List.map_map,Function.comp_def]

theorem printedFixedRestrictionTemplate_injective : Injective printedFixedRestrictionTemplate := by
  intro p q he
  simpa only [printedFixedRestrictionTemplate_eval] using
    congrArg (printedRestrictionTemplateEval 0) he

def printedSuccessorLabelTemplate {a : Ordinal.{u}} {D : DiagramSpec a} {r s : Rank a}
    (F : PrintedSuccessorTemplateFields D r s) : PrintedTrialString :=
  [F.1,Sum.inl F.2.1.length,Sum.inl F.2.2.1.length,Sum.inl F.2.2.2.1.length,Sum.inl F.2.2.2.2.length] ++
    printedPlainTrialString F.2.1 ++ F.2.2.2.2.flatMap (fun q=>[q.2.1,Sum.inl q.2.2.length])

theorem printedSuccessorLabelTemplate_eval {a : Ordinal.{u}} {D : DiagramSpec a} {r s : Rank a}
    (F : PrintedSuccessorTemplateFields D r s) (n : ℕ) :
    printedTrialEval n (printedSuccessorLabelTemplate F) =
      let f := printedSuccessorTemplateEval n F
      [f.1,f.2.1.length,f.2.2.1.length,f.2.2.2.1.length,f.2.2.2.2.length] ++
        f.2.1 ++ f.2.2.2.2.flatMap (fun q=>[q.2.1,q.2.2.length]) := by
  have hl : ∀ l : List (PrintedAlphabetName D s × (ℕ⊕ℕ) × List (PrintedAlphabetName D r)),
    printedTrialEval n (l.flatMap (fun q=>[q.2.1,Sum.inl q.2.2.length])) =
      (l.map (fun q=>(q.1,q.2.1.elim id (n+·),q.2.2))).flatMap (fun q=>[q.2.1,q.2.2.length]) := by
    intro l
    induction l with
    | nil => rfl
    | cons q l ih =>
      simp only [List.flatMap_cons,List.map_cons,printedTrialEval,List.map_append,Sum.elim_inl,id_eq,List.map_nil] at ih ⊢
      rw [ih]
  simp only [printedSuccessorLabelTemplate,printedSuccessorTemplateEval]
  unfold printedTrialEval
  simp only [List.map_append]
  change (printedTrialEval n [F.1,Sum.inl F.2.1.length,Sum.inl F.2.2.1.length,
      Sum.inl F.2.2.2.1.length,Sum.inl F.2.2.2.2.length] ++
    printedTrialEval n (printedPlainTrialString F.2.1)) ++ _ = _
  rw [printedTrialEval_plain]
  have he := hl F.2.2.2.2
  unfold printedTrialEval at he
  rw [he]
  simp [printedTrialEval]

theorem printedSuccessorLabelTemplate_hasVariable {a : Ordinal.{u}} {D : DiagramSpec a}
    {r s : Rank a} (F : PrintedSuccessorTemplateFields D r s)
    (q : PrintedAlphabetName D s × (ℕ⊕ℕ) × List (PrintedAlphabetName D r))
    (hq : q∈F.2.2.2.2) (c : ℕ) (he : q.2.1=Sum.inr c) : Sum.inr c∈printedSuccessorLabelTemplate F := by
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨q,hq,by simp [he]⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedSuccessorLabelTemplate_eval
#print axioms InvariantsUniversality.Chapter4.Interval.printedSuccessorTemplateRestrict_eval

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

set_option maxHeartbeats 1700000 in
theorem printedHiddenRestriction_distinct {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1)
    (p : Option (ParentSpec r)) (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x : Diagram (printedDiagramSpec S))
    (F : PrintedSuccessorTemplateFields (printedDiagramSpec S) r s)
    (L₀ W : List (PrintedAlphabetName (printedDiagramSpec S) r))
    (hTest : List.Forall₂ (AlphabetNameEq (printedDiagramSpec S) x x) L₀ W)
    (mark : printedAllowsMarker (printedDiagramSpec S) r s)
    (lower : List ℕ) (hLower : lower.Nodup)
    (hWords : ∀ i∈lower, ∀ e∈(renderedPrintedOutput S hc E x s i).word,
      PrintedAlphabetName.marker mark e∈L₀)
    (hVars : ∀ q∈F.2.2.2.2, ∀ c, q.2.1=Sum.inr c → q.2.2=W)
    (hSeen : ∀ i∈lower, ∃ q∈F.2.2.2.2, ∃ c, q.2.1=Sum.inr c ∧
      printedSemanticKeyPositions (printedDiagramSpec S) x q.1 (renderedPrintedOutput S hc E x s i).word≠[]) :
    (lower.map (fun i=>
      let v := renderedPrintedOutput S hc E x s i
      (v.label,printedSuccessorTemplateRestrict (printedDiagramSpec S) r s hs hlt p h x F v.word))).Nodup := by
  let D := printedDiagramSpec S
  let lowerWord := fun i => (renderedPrintedOutput S hc E x s i).word
  let ref := printedSuccessorTemplateRestrict D r s hs hlt p h x F
  refine List.Nodup.map_on ?_ hLower
  intro i hi j hj heq
  have hLabel : (renderedPrintedOutput S hc E x s i).label=
      (renderedPrintedOutput S hc E x s j).label := (Prod.mk.inj heq).1
  have hRes : ref (lowerWord i)=ref (lowerWord j) := (Prod.mk.inj heq).2
  obtain ⟨q,hq,c,hc',hVis⟩ := hSeen i hi
  let v := (printedSemanticKeyPositions D x q.1 (lowerWord i),q.2.1,
      printedSuccessorWordProfile D r s hs hlt p h x q.2.2 (lowerWord i))
  have hv : v∈(ref (lowerWord i)).2.2.2.2 :=
    printedSuccessorTemplate_visible_key D r s hs hlt p h x F _ q hq hVis
  rw [hRes] at hv
  obtain ⟨hv, _⟩ := List.mem_filter.mp hv
  obtain ⟨q',hq',he⟩ := List.mem_map.mp hv
  have he' : (printedSemanticKeyPositions D x q'.1 (lowerWord j),q'.2.1,
      printedSuccessorWordProfile D r s hs hlt p h x q'.2.2 (lowerWord j)) = v := he
  have hJ : q'.2.1 = Sum.inr c := (Prod.mk.inj (Prod.mk.inj he').2).1.trans hc'
  have hProfile : printedSuccessorWordProfile D r s hs hlt p h x W (lowerWord i)=
      printedSuccessorWordProfile D r s hs hlt p h x W (lowerWord j) := by
    have he := (Prod.mk.inj (Prod.mk.inj he').2).2
    change printedSuccessorWordProfile D r s hs hlt p h x q'.2.2 (lowerWord j)=
      printedSuccessorWordProfile D r s hs hlt p h x q.2.2 (lowerWord i) at he
    rwa [hVars q hq c hc',hVars q' hq' c hJ,eq_comm] at he
  have move (i : ℕ) :
      printedSuccessorWordProfile D r s hs hlt p h x L₀ (lowerWord i)=
        printedSuccessorWordProfile D r s hs hlt p h x W (lowerWord i) :=
    printedSuccessorWordProfile_semantic D L hc r s hs hlt p h ((prefixEquivalence L hc D r.1).refl x)
      hTest (List.forall₂_same.mpr (fun e _=>alphabetNameEq_refl D L hc x e))
  have hWord := printedMarkerProbes_determine_ordered_lower_word D L hc r s hs hlt p h x L₀
    (lowerWord i) (lowerWord j) mark
    (fun e he=>(List.mem_append.mp he).elim (hWords i hi e) (hWords j hj e))
    ((move i).trans (hProfile.trans (move j).symm))
  exact printedRenderedOutput_identifies_slot S hc E s x i j hLabel hWord

set_option maxHeartbeats 1700000 in
theorem printedHiddenTrial_legal {a : Ordinal.{u}}
    (tag : Rank a↪ℕ) (r t : Rank a) (hrt : r≠t)
    (label : PrintedTrialString) (hLabel : ∃ c, Sum.inr c∈label)
    (low : List ((List ℕ × PrintedRestrictionTemplate) × Bool))
    (high : List (PrintedRestrictionCode × Bool))
    (hLow : (low.map Prod.fst).Nodup)
    (hHigh : (high.map Prod.fst).Nodup)
    (hVar : ∀ q∈low, ∃ b∈q.1.2.2.2.2.2, ∃ c, b.2.1=Sum.inr c) :
    PrintedTrialLegal
      ((low.map (fun q=>(printedLookupTemplate tag r (printedPlainTrialString q.1.1) q.1.2,q.2)))++
        (high.map (fun q=>(printedLookupTemplate tag t label (printedFixedRestrictionTemplate q.1),q.2)))) := by
  apply (printedTrialLegal_iff_distinct_templates _).mpr
  constructor
  · intro k hk
    rcases List.mem_append.mp hk with hk|hk
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hk
      obtain ⟨b,hb,c,hc⟩ := hVar q hq
      exact ⟨c,printedLookupTemplate_hasVariable_triple tag r _ _ b hb c hc⟩
    · obtain ⟨q,_,rfl⟩ := List.mem_map.mp hk
      obtain ⟨c,hc⟩ := hLabel
      exact ⟨c,printedTemplateFrames_keeps (s:=label) (by simp) hc⟩
  · simp only [List.map_append,List.map_map,Function.comp_def]
    apply List.nodup_append.mpr
    refine ⟨?_,?_,?_⟩
    · have hI : Injective (fun k : List ℕ×PrintedRestrictionTemplate=>
          printedLookupTemplate tag r (printedPlainTrialString k.1) k.2) := by
        intro i j he
        have h : (r,printedPlainTrialString i.1,i.2)=(r,printedPlainTrialString j.1,j.2) :=
          printedLookupTemplate_injective tag he
        exact Prod.ext (printedPlainTrialString_injective (Prod.mk.inj (Prod.mk.inj h).2).1)
          (Prod.mk.inj (Prod.mk.inj h).2).2
      simpa only [List.map_map,Function.comp_def] using hLow.map hI
    · have hI : Injective (fun k : PrintedRestrictionCode =>
          printedLookupTemplate tag t label (printedFixedRestrictionTemplate k)) := by
        intro i j he
        have h : (t,label,printedFixedRestrictionTemplate i)=(t,label,printedFixedRestrictionTemplate j) :=
          printedLookupTemplate_injective tag he
        exact printedFixedRestrictionTemplate_injective (Prod.mk.inj (Prod.mk.inj h).2).2
      simpa only [List.map_map,Function.comp_def] using hHigh.map hI
    · intro u hu v hv he
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
      have h : (r,printedPlainTrialString i.1.1,i.1.2)=(t,label,printedFixedRestrictionTemplate j.1) :=
        printedLookupTemplate_injective tag he
      exact hrt (Prod.mk.inj h).1

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedHiddenRestriction_distinct
#print axioms InvariantsUniversality.Chapter4.Interval.printedHiddenTrial_legal

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

def printedSplicedHiddenFields {a : Ordinal.{u}} {D : DiagramSpec a}
    (E : PrintedAlphabetEnumerators D) (r s : Rank a)
    (PL : List ℕ) (PW : List (PrintedAlphabetName D r))
    (keep : ℕ→Bool) (B : NumberedSuccessorBody) (W : List (ℕ×ℕ×List ℕ)) :
    PrintedSuccessorTemplateFields D r s :=
  (Sum.inl B.1,PL,PW,B.2.1.map (E.read r),
    ((B.2.2.filter (fun t=>keep t.1)).map
        (fun t=>(E.read s t.1,Sum.inl t.2.1,t.2.2.map (E.read r)))) ++
      W.map (fun t=>(E.read s t.1,Sum.inr t.2.1,t.2.2.map (E.read r))))

theorem printedSplicedHiddenFields_eval {a : Ordinal.{u}} {D : DiagramSpec a}
    (E : PrintedAlphabetEnumerators D) (r s : Rank a)
    (PL : List ℕ) (PW : List (PrintedAlphabetName D r))
    (keep : ℕ→Bool) (B : NumberedSuccessorBody) (W : List (ℕ×ℕ×List ℕ)) (n : ℕ) :
    printedSuccessorTemplateEval n (printedSplicedHiddenFields E r s PL PW keep B W)=
      let c := printedSpliceHiddenNumbered keep n B W
      (c.1,PL,PW,c.2.1.map (E.read r),
        c.2.2.map (fun t=>(E.read s t.1,t.2.1,t.2.2.map (E.read r)))) := by
  simp [printedSuccessorTemplateEval,printedSplicedHiddenFields,printedSpliceHiddenNumbered,
    printedMoveHiddenTriples,List.map_append,List.map_map,Function.comp_def]

def printedSuccessorTemplateWord {a : Ordinal.{u}} {D : DiagramSpec a} {r s : Rank a}
    (mark : printedAllowsMarker D r s) (F : PrintedSuccessorTemplateFields D r s) :
    List (PrintedAlphabetName D r) :=
  F.2.2.1 ++ F.2.2.2.1 ++ F.2.2.2.2.flatMap (fun q=>.marker mark q.1 :: q.2.2)

theorem printedSplicedHiddenFields_realization {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r s : Rank a)
    (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x : Diagram (printedDiagramSpec S)) (parent i n : ℕ)
    (hi : printedHasParent (D:=printedDiagramSpec S) p parent i)
    (keep : ℕ→Bool) (B : NumberedSuccessorBody) (W : List (ℕ×ℕ×List ℕ))
    (hBody : printedNumberedBodyAt S hc E r s x i=printedSpliceHiddenNumbered keep n B W)
    (mark : printedAllowsMarker (printedDiagramSpec S) r s) :
    let P := printedCatalogueParentData S hc E r p x parent
    let F := printedSplicedHiddenFields E r s P.1 P.2 keep B W
    printedLiteralSuccessorFields_at S hc E r s p x i=printedSuccessorTemplateEval n F ∧
    (renderedPrintedOutput S hc E x r i).label=printedTrialEval n (printedSuccessorLabelTemplate F) ∧
    (renderedPrintedOutput S hc E x r i).word=printedSuccessorTemplateWord mark F := by
  let P := printedCatalogueParentData S hc E r p x parent
  let F := printedSplicedHiddenFields E r s P.1 P.2 keep B W
  have hEval := printedSplicedHiddenFields_eval E r s P.1 P.2 keep B W n
  refine ⟨?_,?_⟩
  · rw [printedLiteralSuccessorFields_at_with_parent S hc E r s p x parent i hi]
    exact hBody ▸ hEval.symm
  · have hRender : renderedPrintedOutput S hc E x r i =
          renderPrintedSuccessor E mark (printedSpliceHiddenNumbered keep n B W) P.1 P.2 := by
      rw [renderedPrintedOutput_successor_data S hc E r s hs hlt p h x i]
      dsimp only
      rw [hBody]
      cases p with
      | none => rfl
      | some P' =>
        change P'.parent i=parent at hi
        simp only [P,printedCatalogueParentData,hi]
    rw [hRender,printedSuccessorLabelTemplate_eval]
    constructor
    · rw [hEval]
      simp [renderPrintedSuccessor,List.flatMap_map]
    · simp [P,renderPrintedSuccessor,printedSuccessorTemplateWord,printedSplicedHiddenFields,
        printedSpliceHiddenNumbered,printedMoveHiddenTriples,List.flatMap_append,List.flatMap_map]

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedSplicedHiddenFields_realization

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

set_option maxHeartbeats 3000000 in
/-- Read the actual new hidden member from one coherent lookup trial.
The old common class stays fixed on every shared word, not just on
the finite requests; one offset template supplies all new scores. -/
theorem printedActualCorpus_hidden_trial {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (parts : ℕ→Set ℕ) (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈parts i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (r s t : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1)
    (p : Option (ParentSpec r)) (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (hts : r.1+1=t.1) (htl : r.1<t.1) (p' : Option (ParentSpec t))
    (ht : (printedDiagramSpec S).shape t=.successor ⟨r,htl⟩ hts p')
    (x : Diagram (printedDiagramSpec S)) (parent i₀ part : ℕ)
    (hPar : printedHasParent (D:=printedDiagramSpec S) p parent i₀)
    (H : Set (PrintedAlphabetName (printedDiagramSpec S) s))
    (hH : ∀ {u v}, AlphabetNameEq (printedDiagramSpec S) x x u v → v∈H → u∈H)
    (W : List (ℕ×ℕ×List ℕ)) (hW : W≠[])
    (hHidden : ∀ q∈W, E.read s q.1∉H)
    (hLegal : LegalNumberedSuccessorBody (printedDiagramSpec S) L hc s r (E.read s) (E.read r) x
      (printedSpliceHiddenNumbered (fun n=>decide (E.read s n∈H)) 0 (printedNumberedBodyAt S hc E r s x i₀) W))
    (lower upper : List (ℕ×Bool)) (Used : Finset ℕ)
    (hTests : let D := printedDiagramSpec S
      let P := printedCatalogueParentData S hc E r p x parent
      let F := printedSplicedHiddenFields E r s P.1 P.2 (fun n=>decide (E.read s n∈H))
        (printedNumberedBodyAt S hc E r s x i₀) W
      let mark : printedAllowsMarker D r s := by rw [printedAllowsMarker,h]
      let l := lower.map (fun q => let v := renderedPrintedOutput S hc E x s q.1
        ((v.label,printedSuccessorTemplateRestrict D r s hs hlt p h x F v.word),q.2))
      let u := upper.map (fun q => (printedLiteralRestriction D t r hts htl p' ht x
        (printedLiteralSuccessorFields_at S hc E t r p' x q.1) (printedSuccessorTemplateWord mark F),q.2))
      (l.map Prod.fst).Nodup ∧ (u.map Prod.fst).Nodup ∧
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
      (∀ q∈lower, (Eq.mp (congrArg Shape.Entry h) (C r i) : ℕ→Bool) q.1=q.2) ∧
      (∀ q∈upper, (Eq.mp (congrArg Shape.Entry ht) (C t q.1) : ℕ→Bool) i=q.2) := by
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
  let u := fun q : ℕ×Bool => (printedLiteralRestriction D t r hts htl p' ht x
    (printedLiteralSuccessorFields_at S hc E t r p' x q.1) (printedSuccessorTemplateWord mark F),q.2)
  let label := printedSuccessorLabelTemplate F
  let fₗ := fun q : (List ℕ×PrintedRestrictionTemplate)×Bool =>
    (printedLookupTemplate tag r (printedPlainTrialString q.1.1) q.1.2,q.2)
  let fᵤ := fun q : PrintedRestrictionCode×Bool =>
    (printedLookupTemplate tag t label (printedFixedRestrictionTemplate q.1),q.2)
  let bank := (lower.map l).map fₗ ++ (upper.map u).map fᵤ
  obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil _ hW
  have hv : (E.read s w.1,Sum.inr w.2.1,w.2.2.map (E.read r)) ∈ F.2.2.2.2 :=
    List.mem_append_right _ (List.mem_map_of_mem hw)
  have hLabel : ∃ c, Sum.inr c∈label :=
    ⟨w.2.1,printedSuccessorLabelTemplate_hasVariable F _ hv _ rfl⟩
  have hLT : PrintedTrialLegal bank :=
    printedHiddenTrial_legal tag r t (fun e=>(ne_of_lt htl) (congrArg Subtype.val e))
      label hLabel (lower.map l) (upper.map u) hTests.1 hTests.2.1 hTests.2.2
  obtain ⟨f,hf,hF⟩ := printedActualCorpus_hidden_restriction S hc E r s hs hlt p h x parent i₀
    hPar H (fun {_ _} => hH) W hW hHidden hLegal
  have hFinite : (f ⁻¹' (↑Used : Set ℕ)).Finite := Used.finite_toSet.preimage hf.injOn
  obtain ⟨k,hk⟩ := hFinite.bddAbove
  obtain ⟨n,_,hn,hA'⟩ := hA part bank (k+1) hLT
  have hFresh : f n∉Used := fun hh => (not_le_of_gt (Nat.lt_add_one k)) (hn.trans (hk hh))
  obtain ⟨hFields,hLabel',hWord⟩ := printedSplicedHiddenFields_realization S hc E r s hs hlt p h
    x parent (f n) n (hF n).1 keep B W (hF n).2.1 mark
  refine ⟨f n,hFresh,(hF n).1,(hF n).2.2,?_,?_,?_⟩
  · intro j hj
    change (Eq.mp (congrArg Shape.Entry h) (C r (f n)) : ℕ→Bool) j =
      (Eq.mp (congrArg Shape.Entry h) (C r i₀) : ℕ→Bool) j
    rw [printedConcreteMasterCorpus_succ_read S hc tag E Q T r s hs hlt p h x (f n) j,
      printedConcreteMasterCorpus_succ_read S hc tag E Q T r s hs hlt p h x i₀ j]
    exact congrArg (T r (renderedPrintedOutput S hc E x s j).label) ((hF n).2.2 _ hj)
  · intro q hq
    have hMem : fₗ (l q) ∈ bank :=
      List.mem_append_left _ (List.mem_map_of_mem (List.mem_map_of_mem hq))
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
  · intro q hq
    have hMem : fᵤ (u q) ∈ bank :=
      List.mem_append_right _ (List.mem_map_of_mem (List.mem_map_of_mem hq))
    have he := hA' _ hMem
    change A (printedTrialEval n (printedLookupTemplate tag t label (printedFixedRestrictionTemplate (u q).1)))=
      q.2 at he
    rw [printedLookupTemplate_eval,printedFixedRestrictionTemplate_eval,←hLabel'] at he
    change A (printedLookupKey tag t (renderedPrintedOutput S hc E x r (f n)).label
      (printedLiteralRestriction D t r hts htl p' ht x (printedLiteralSuccessorFields_at S hc E t r p' x q.1)
        (printedSuccessorTemplateWord mark F)))=q.2 at he
    rw [←hWord] at he
    change (Eq.mp (congrArg Shape.Entry ht) (C t q.1) : ℕ→Bool) (f n)=q.2
    rw [printedConcreteMasterCorpus_succ_read S hc tag E Q T t r hts htl p' ht x q.1 (f n)]
    exact he

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedActualCorpus_hidden_trial

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

def printedHiddenTriplesFromKeys (keys W : List ℕ) : List (ℕ×ℕ×List ℕ) :=
  keys.zipIdx.map (fun q=>(q.1,q.2,W))

theorem printedHiddenTriplesFromKeys_keys (keys W : List ℕ) :
    (printedHiddenTriplesFromKeys keys W).map Prod.fst=keys := by
  apply List.ext_getElem
  · simp [printedHiddenTriplesFromKeys]
  · intro i a b
    simp [printedHiddenTriplesFromKeys,List.getElem_zipIdx]

theorem printedHiddenTriplesFromKeys_words {keys W : List ℕ} {q : ℕ×ℕ×List ℕ}
    (h : q∈printedHiddenTriplesFromKeys keys W) : q.2.2=W := by
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
  rfl

theorem printedSplicedHiddenFields_word_suffix {a : Ordinal.{u}} {D : DiagramSpec a}
    (E : PrintedAlphabetEnumerators D) (r s : Rank a)
    (PL : List ℕ) (PW : List (PrintedAlphabetName D r))
    (keep : ℕ→Bool) (B : NumberedSuccessorBody) (keys W : List ℕ)
    (hKeys : keys≠[]) (mark : printedAllowsMarker D r s) :
    ∃ U, printedSuccessorTemplateWord mark
      (printedSplicedHiddenFields E r s PL PW keep B (printedHiddenTriplesFromKeys keys W))=
        U++W.map (E.read r) := by
  let new := printedHiddenTriplesFromKeys keys W
  have hNew : new≠[] := by
    intro he
    have e := printedHiddenTriplesFromKeys_keys keys W
    rw [show printedHiddenTriplesFromKeys keys W=[] from he] at e
    exact hKeys e.symm
  let w := new.getLast hNew
  have hW : w.2.2=W := printedHiddenTriplesFromKeys_words (List.getLast_mem hNew)
  have he : new=new.dropLast++[w] := (List.dropLast_append_getLast hNew).symm
  change _ = _ at hW
  simp only [printedSuccessorTemplateWord,printedSplicedHiddenFields,List.flatMap_append,List.flatMap_map,
    ←List.append_assoc]
  change ∃ U, _ ++ new.flatMap (fun q=>
    PrintedAlphabetName.marker mark (E.read s q.1)::q.2.2.map (E.read r))=U++W.map (E.read r)
  rw [he,List.flatMap_append]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,hW]
  refine ⟨PW ++ (B.2.1.map (E.read r)) ++
    (B.2.2.filter (fun t=>keep t.1)).flatMap
      (fun q=>PrintedAlphabetName.marker mark (E.read s q.1)::q.2.2.map (E.read r)) ++
    new.dropLast.flatMap (fun q=>PrintedAlphabetName.marker mark (E.read s q.1)::q.2.2.map (E.read r)) ++
    [PrintedAlphabetName.marker mark (E.read s w.1)],by simp [List.append_assoc]⟩

set_option maxHeartbeats 3500000 in
/-- Full existing-class donor clause with actual hidden integers.
Only inputs are the finite incident requests, each free lower
request touching the private side, and a nonempty private alphabet.
The witnesses, hidden keys and simultaneous table experiment are
built from the concrete corpus. -/
theorem printedActualCorpus_hidden_donor {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (parts : ℕ→Set ℕ) (A : List ℕ→Bool)
    (hA : ∀ i p k, PrintedTrialLegal p →
      ∃ n∈parts i, k≤n ∧ ∀ t∈p, A (printedTrialEval n t.1)=t.2)
    (r s t : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1)
    (p : Option (ParentSpec r)) (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (hts : r.1+1=t.1) (htl : r.1<t.1) (p' : Option (ParentSpec t))
    (ht : (printedDiagramSpec S).shape t=.successor ⟨r,htl⟩ hts p')
    (x : Diagram (printedDiagramSpec S)) (parent i₀ part : ℕ)
    (hPar : printedHasParent (D:=printedDiagramSpec S) p parent i₀)
    (H : Set (PrintedAlphabetName (printedDiagramSpec S) s))
    (hH : ∀ {u v}, AlphabetNameEq (printedDiagramSpec S) x x u v → v∈H → u∈H)
    (d : PrintedAlphabetName (printedDiagramSpec S) s) (hd : d∉H)
    (lower upper : List (ℕ×Bool)) (Used : Finset ℕ)
    (hLo : (lower.map Prod.fst).Nodup) (hUp : (upper.map Prod.fst).Nodup)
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
      (∀ q∈lower, (Eq.mp (congrArg Shape.Entry h) (C r i) : ℕ→Bool) q.1=q.2) ∧
      (∀ q∈upper, (Eq.mp (congrArg Shape.Entry ht) (C t q.1) : ℕ→Bool) i=q.2) := by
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
  obtain ⟨tail,hTail,_,hUp'⟩ := printedUpperPorts_prepare_after_prefix S hc E r t hts htl p' ht x [] []
    (upper.map Prod.fst) hUp
  let W := tests++tail
  have hNorm : ∀ z∈W, firstAlphabetOccurrence D L hc (E.read r) x z=z :=
    fun z hz=>(List.mem_append.mp hz).elim (hTest.1 z) (hTail z)
  have hProbe : List.Forall₂ (AlphabetNameEq D x x)
      (probe++tail.map (E.read r)) (W.map (E.read r)) := by
    rw [List.map_append]
    exact List.rel_append hTest.2 (List.forall₂_same.mpr (fun e _=>alphabetNameEq_refl D L hc x e))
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
      PrintedAlphabetName.marker mark e∈probe++tail.map (E.read r) := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hi
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨q,hq,List.mem_map_of_mem he⟩)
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
  obtain ⟨U,hU⟩ := printedSplicedHiddenFields_word_suffix E r s P.1 P.2 keep V K W hk₀ mark
  have high : ((upper.map Prod.fst).map (fun i=>printedLiteralRestriction D t r hts htl p' ht x
      (printedLiteralSuccessorFields_at S hc E t r p' x i) (printedSuccessorTemplateWord mark F))).Nodup := by
    refine List.Nodup.map_on ?_ hUp
    intro i hi j hj he
    change printedLiteralRestriction D t r hts htl p' ht x _
      (printedSuccessorTemplateWord mark F)=printedLiteralRestriction D t r hts htl p' ht x _
      (printedSuccessorTemplateWord mark F) at he
    rw [show printedSuccessorTemplateWord mark F=U++W.map (E.read r) from hU,List.map_append] at he
    let fld := printedLiteralSuccessorFields_at S hc E t r p' x
    let X := U++tests.map (E.read r)
    have he' : printedLiteralRestriction D t r hts htl p' ht x (fld i) (X++tail.map (E.read r))=
        printedLiteralRestriction D t r hts htl p' ht x (fld j) (X++tail.map (E.read r)) := by
      simpa only [X,List.append_assoc] using he
    have e := congrArg (printedDropRestriction X.length) he'
    rw [printedRestriction_drop,printedRestriction_drop] at e
    have hN := (List.nodup_map_iff_inj_on hUp).mp hUp'
    exact hN i hi j hj (by simpa only [List.nil_append] using e)
  apply printedActualCorpus_hidden_trial S hc tag E Q parts A hA r s t hs hlt p h hts htl p' ht
    x parent i₀ part hPar H (fun {_ _}=>hH) W₀ hw₀
    (fun q hq=>hPrivateKey _ (hMember q hq)) hLegal lower upper Used
  refine ⟨?_,?_,?_⟩
  · simpa only [List.map_map,Function.comp_def] using low
  · simpa only [List.map_map,Function.comp_def] using high
  · intro l hl
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hl
    obtain ⟨v,hv,c,hc,hVis⟩ := hSeen q.1 (List.mem_map_of_mem hq)
    exact ⟨_,printedSuccessorTemplate_visible_key D r s hs hlt p h x F _ v hv hVis,c,hc⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedActualCorpus_hidden_donor
