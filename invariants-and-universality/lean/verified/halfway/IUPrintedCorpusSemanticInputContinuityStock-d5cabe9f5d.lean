import IUPrintedCorpusAllPrefixStock

universe u v w z

open Lean in
macro "semanticRenderAtStep" : term =>
  pure (mkCIdent ((Name.num (Name.str (Name.str Name.anonymous "_private") "IUPrintedCorpusAllPrefixStock") 0) ++
    `InvariantsUniversality.Chapter4.Interval.renderPrintedAtStep))

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology MeasureTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

/-- The topological input domain needs pairwise distinct semantic
values, not raw successor rows across distinct address parents. -/
def printedSemanticInputDiagrams {a : Ordinal.{u}} (D : DiagramSpec a) : Set (Diagram D) :=
  {x | injectivePrefixValues D a x}

theorem firstAlphabetOccurrence_constant_on_generic_semInput {a : Ordinal.{u}}
    (D : DiagramSpec a) (L : LadderSystem.{u}) (hc : Countable (Iio a))
    {r : Rank a} (enum : ℕ → PrintedAlphabetName D r)
    (x y : Diagram D) (hx : x ∈ printedSemanticInputDiagrams D) (hy : y ∈ printedSemanticInputDiagrams D)
    (n : ℕ) :
    firstAlphabetOccurrence D L hc enum x n = firstAlphabetOccurrence D L hc enum y n := by
  unfold firstAlphabetOccurrence
  exact Nat.find_congr (alphabetNameEq_refl D L hc x (enum n)) (fun i _ =>
    (alphabetNameEq_on_injective D L hc (hx) _ _).trans
      (alphabetNameEq_on_injective D L hc (hy) _ _).symm)


theorem printedNeighborMembership_on_generic_semInput {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Iio a))
    {x : Diagram D} (hx : x ∈ printedSemanticInputDiagrams D)
    (s : Rank a) (row : ℕ → Bool) (n : ℕ) :
    printedNeighborMembership D x s row (.actual s n) ↔ row n = true := by
  constructor
  · intro h
    obtain ⟨i,hi,he⟩ := h
    have he' := hx s s.2 i n he
    simpa only [he'] using hi
  · intro h
    exact ⟨n,h,(readsFullVertex L hc D s).equivalence.refl (x,n)⟩


theorem legalNumberedSuccessorBody_const_on_generic_semInput {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Iio a)) (s r : Rank a)
    (enS : ℕ → PrintedAlphabetName D s) (enR : ℕ → PrintedAlphabetName D r)
    {x y : Diagram D} (hx : x ∈ printedSemanticInputDiagrams D) (hy : y ∈ printedSemanticInputDiagrams D)
    (p : NumberedSuccessorBody) :
    LegalNumberedSuccessorBody D L hc s r enS enR x p ↔
      LegalNumberedSuccessorBody D L hc s r enS enR y p := by
  unfold LegalNumberedSuccessorBody
  simp only [firstAlphabetOccurrence_constant_on_generic_semInput D L hc enS x y hx hy,
    firstAlphabetOccurrence_constant_on_generic_semInput D L hc enR x y hx hy]


theorem successorBodyRoster_constant_on_generic_semInput {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Iio a)) (s r : Rank a)
    (enS : ℕ → PrintedAlphabetName D s) (enR : ℕ → PrintedAlphabetName D r)
    {x y : Diagram D} (hx : x ∈ printedSemanticInputDiagrams D) (hy : y ∈ printedSemanticInputDiagrams D)
    (n : ℕ) :
    successorBodyRoster D L hc s r enS enR x n = successorBodyRoster D L hc s r enS enR y n := by
  unfold successorBodyRoster
  apply congrArg fixedNumberedSuccessorBodies
  exact activeRosterIndex_eq_of_same_active _ _
    (fun i => legalNumberedSuccessorBody_const_on_generic_semInput D L hc s r enS enR hx hy _) n


theorem printedWordBodyRoster_constant_on_generic_semInput {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Iio a)) {r : Rank a}
    (enum : ℕ → PrintedAlphabetName D r) (P : Type*) [Countable P] [Nonempty P]
    {x y : Diagram D} (hx : x ∈ printedSemanticInputDiagrams D) (hy : y ∈ printedSemanticInputDiagrams D)
    (n : ℕ) :
    printedWordBodyRoster D L hc enum P x n = printedWordBodyRoster D L hc enum P y n := by
  unfold printedWordBodyRoster
  apply congrArg (fixedNumberedWordBodies P)
  exact activeRosterIndex_eq_of_same_active _ _
    (fun i => by simp only [LegalNumberedWordBody,
      firstAlphabetOccurrence_constant_on_generic_semInput D L hc enum x y hx hy]) n


theorem renderedPrintedOutput_const_on_generic_semInput {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Iio a))
    (enum : PrintedAlphabetEnumerators (printedDiagramSpec S))
    {x y : Diagram (printedDiagramSpec S)} (hx : x ∈ printedSemanticInputDiagrams (printedDiagramSpec S))
    (hy : y ∈ printedSemanticInputDiagrams (printedDiagramSpec S)) (r : Rank a) (n : ℕ) :
    renderedPrintedOutput S hc enum x r n = renderedPrintedOutput S hc enum y r n := by
  let D := printedDiagramSpec S
  induction r using (InvImage.wf (fun q : Rank a => q.1) wellFounded_lt).induction generalizing n with
  | h r ih =>
    rw [renderedPrintedOutput_unfold,renderedPrintedOutput_unfold]
    suffices hStep : ∀ shape : {sh : Shape r // D.shape r = sh},
        semanticRenderAtStep S hc enum x r (fun q => renderedPrintedOutput S hc enum x q.1) n shape =
          semanticRenderAtStep S hc enum y r (fun q => renderedPrintedOutput S hc enum y q.1) n shape
        from hStep _
    intro ⟨sh,hSh⟩
    cases sh with
    | base hZ =>
      exact congrArg (renderPrintedBottom enum) (printedWordBodyRoster_constant_on_generic_semInput
        D L hc (enum.read r) Unit hx hy n)
    | successor s hs parent =>
      let slot := (printedDiagramAddressData S).atlas.slot r n
      let hMark : printedAllowsMarker D r s.1 := by rw [printedAllowsMarker,hSh]
      have hBody := successorBodyRoster_constant_on_generic_semInput D L hc s.1 r
        (enum.read s.1) (enum.read r) hx hy slot
      cases parent with
      | none => exact congrArg (fun b => renderPrintedSuccessor enum hMark b [] []) hBody
      | some k =>
        have hPar := ih k.rank.1 k.rank.2 (k.parent n)
        exact congrArg₂ (fun b (q : PrintedRenderedOutput D k.rank.1) =>
          renderPrintedSuccessor enum hMark b q.label
            (q.word.map (fun p => printedNameLift D k.rank.1 p r k.rank.2.le))) hBody hPar
    | limit hl ladder code =>
      let P := NumberedWordBody (List ℕ)
      let Eval (b : P) (q : ∀ j : Fin b.1.length, PrintedRenderedOutput D (ladder j.1).1) :=
        renderPrintedLimit enum b (List.ofFn (fun j => (q j).label))
          (List.ofFn (fun j => (q j).word.map
            (fun e => printedNameLift D (ladder j.1).1 e r (ladder j.1).2.le)))
      let source (b : P) (j : Fin b.1.length) :=
        renderedPrintedOutput S hc enum x (ladder j.1).1 (renderedFinitePrefixNode b.1 j code)
      let target (b : P) (j : Fin b.1.length) :=
        renderedPrintedOutput S hc enum y (ladder j.1).1 (renderedFinitePrefixNode b.1 j code)
      change Eval (printedWordBodyRoster D L hc (enum.read r) (List ℕ) x n) (source _) =
        Eval (printedWordBodyRoster D L hc (enum.read r) (List ℕ) y n) (target _)
      rw [printedWordBodyRoster_constant_on_generic_semInput D L hc (enum.read r) (List ℕ) hx hy n]
      apply congrArg (Eval _)
      funext j
      exact ih (ladder j.1).1 (ladder j.1).2 (renderedFinitePrefixNode _ j code)


theorem renderedPrintedOutput_clopen_on_generic_semInput {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Iio a))
    (enum : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r : Rank a) (n : ℕ)
    (b : PrintedRenderedOutput (printedDiagramSpec S) r) :
    IsClopen {x : printedSemanticInputDiagrams (printedDiagramSpec S) |
      renderedPrintedOutput S hc enum x.1 r n = b} := by
  classical
  by_cases hh : ∃ x : printedSemanticInputDiagrams (printedDiagramSpec S),
      renderedPrintedOutput S hc enum x.1 r n = b
  · obtain ⟨x,hx⟩ := hh
    have heq : {y : printedSemanticInputDiagrams (printedDiagramSpec S) |
        renderedPrintedOutput S hc enum y.1 r n = b} = univ := by
      ext y
      exact ⟨fun _ => trivial,fun _ =>
        (renderedPrintedOutput_const_on_generic_semInput S hc enum y.2 x.2 r n).trans hx⟩
    rw [heq]
    exact isClopen_univ
  · have heq : {y : printedSemanticInputDiagrams (printedDiagramSpec S) |
        renderedPrintedOutput S hc enum y.1 r n = b} = ∅ := by
      ext y
      exact ⟨fun h => hh ⟨y,h⟩,False.elim⟩
    rw [heq]
    exact isClopen_empty


theorem printedFirstNameIndex_read_semInput {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u})
    (hc : Countable (Iio a)) {r : Rank a} (E : PrintedAlphabetEnumerators D)
    (q : PrintedAlphabetName D r) :
    CountableFieldRead (printedSemanticInputDiagrams D)
      (fun x => printedFirstNameIndex D L hc E x q) := by
  let i := surjInv (E.onto r) q
  refine ⟨fun j => (MeasurableSet.singleton j).preimage
    (firstAlphabetOccurrence_borel D L hc (E.read r) i), fun j => ?_⟩
  by_cases h : ∃ x : printedSemanticInputDiagrams D, printedFirstNameIndex D L hc E x.1 q = j
  · obtain ⟨x,hx⟩ := h
    have he : {y : printedSemanticInputDiagrams D | printedFirstNameIndex D L hc E y.1 q = j} = univ := by
      ext y
      simp only [mem_ofPred_eq,mem_univ,iff_true]
      change firstAlphabetOccurrence D L hc (E.read r) y.1 i = j
      exact (firstAlphabetOccurrence_constant_on_generic_semInput D L hc (E.read r) y.1 x.1 y.2 x.2 i).trans hx
    rw [he]
    exact isClopen_univ
  · rw [show {y : printedSemanticInputDiagrams D | printedFirstNameIndex D L hc E y.1 q = j} = ∅ from
      eq_empty_iff_forall_notMem.mpr (fun x hx => h ⟨x,hx⟩)]
    exact isClopen_empty



theorem printedSameNameBit_read_semInput {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Rank a))
    {r : Rank a} (p q : PrintedAlphabetName D r) :
    CountableFieldRead (printedSemanticInputDiagrams D)
      (fun x => decide (AlphabetNameEq D x x p q)) := by
  refine CountableFieldRead.decidePred _ _
    ((printedNameComparison_borel D L hc p q).preimage (measurable_id.prodMk measurable_id)) ?_
  have ge : ∀ x : printedSemanticInputDiagrams D, AlphabetNameEq D x.1 x.1 p q ↔ p=q :=
    fun x => alphabetNameEq_on_injective D L hc (x.2) p q
  by_cases h : p=q
  · have e : {x : printedSemanticInputDiagrams D | AlphabetNameEq D x.1 x.1 p q} = univ := by
      ext x
      exact ⟨fun _=>mem_univ x,fun _=>(ge x).mpr h⟩
    rw [e]
    exact isClopen_univ
  · have e : {x : printedSemanticInputDiagrams D | AlphabetNameEq D x.1 x.1 p q} = ∅ := by
      ext x
      exact ⟨fun hd=>(h ((ge x).mp hd)).elim,fun hd=>hd.elim⟩
    rw [e]
    exact isClopen_empty


theorem printedNeighborBit_read_semInput {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Rank a))
    (s : Rank a) (row : Diagram D→ℕ→Bool)
    (hRow : ∀ n, CountableFieldRead (printedSemanticInputDiagrams D) (fun x=>row x n))
    (p : PrintedAlphabetName D s) :
    CountableFieldRead (printedSemanticInputDiagrams D)
      (fun x => decide (printedNeighborMembership D x s (row x) p)) := by
  have hm : Measurable row := measurable_pi_iff.mpr (fun n=>measurable_to_countable' (hRow n).b)
  refine CountableFieldRead.decidePred _ _
    (printedNeighborMembership_borel D L hc s row hm p) ?_
  cases p with
  | actual _ n =>
    have e : {x : printedSemanticInputDiagrams D | printedNeighborMembership D x.1 s (row x.1) (.actual s n)} =
        {x : printedSemanticInputDiagrams D | row x.1 n=true} := Set.ext
      (fun x=>printedNeighborMembership_on_generic_semInput D L hc x.2 s (row x.1) n)
    rw [e]
    exact (hRow n).c true
  | dummy => exact isClopen_empty
  | marker => exact isClopen_empty


theorem printedParentIndicator_read_semInput {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Rank a))
    {s : Rank a} (q : Option (PrintedAlphabetName D s)) (p : PrintedAlphabetName D s) :
    CountableFieldRead (printedSemanticInputDiagrams D)
      (fun x=>decide (alphabetParentIndicator D x q p)) := by
  cases q with
  | none =>
    have e : (fun x : Diagram D => decide (alphabetParentIndicator D x none p)) = fun _=>false := by
      funext x
      simp [alphabetParentIndicator]
    rw [e]
    exact CountableFieldRead.const _ false
  | some q =>
    have e : (fun x : Diagram D => decide (alphabetParentIndicator D x (some q) p)) =
        (fun x=>decide (AlphabetNameEq D x x p q)) := by
      funext x
      simp [alphabetParentIndicator]
    rw [e]
    exact printedSameNameBit_read_semInput D L hc p q


theorem printedActualSuccessorRho_read_semInput {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Rank a))
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (pa : Option (ParentSpec r))
    (h : D.shape r=.successor ⟨s,hlt⟩ hs pa) (i : ℕ) (p : PrintedAlphabetName D s) :
    CountableFieldRead (printedSemanticInputDiagrams D)
      (fun x => printedSuccessorRho D x s
        (Eq.mp (congrArg Shape.Entry h) (x r i)) (printedSuccessorParentName D r s hs pa i) p) := by
  let R (x : Diagram D) : ℕ→Bool := Eq.mp (congrArg Shape.Entry h) (x r i)
  have hR (n : ℕ) : CountableFieldRead (printedSemanticInputDiagrams D) (fun x=>R x n) := by
    have hm : Measurable (fun x : Diagram D=>R x n) := by
      have hc := printedShapeCast_measurable h
      exact (measurable_pi_apply n).comp (hc.comp ((measurable_pi_apply i).comp (measurable_pi_apply r)))
    have hC : Continuous (fun x : Diagram D=>R x n) := by
      have hc := printedShapeCast_continuous h
      exact (continuous_apply n).comp (hc.comp ((continuous_apply i).comp (continuous_apply r)))
    exact ⟨fun b => hm (measurableSet_singleton b),fun b => (isClopen_discrete {b}).preimage
      (hC.comp continuous_subtype_val)⟩
  let Q := printedSuccessorParentName D r s hs pa i
  have hh := (printedNeighborBit_read_semInput D L hc s R hR p).pair
    (printedParentIndicator_read_semInput D L hc Q p)
  let convertBit := fun t : Bool × Bool => 2*(if t.1 then 1 else 0)+(if t.2 then 1 else 0)
  have hh₀ := hh.map convertBit
  have e : (fun x => printedSuccessorRho D x s (R x) Q p) = convertBit ∘
      (fun x => (decide (printedNeighborMembership D x s (R x) p),
        decide (alphabetParentIndicator D x Q p))) := by
    funext x
    unfold printedSuccessorRho convertBit
    by_cases h₀ : printedNeighborMembership D x s (R x) p <;>
      by_cases h₁ : alphabetParentIndicator D x Q p <;> simp [h₀,h₁]
  rw [e]
  exact hh₀


theorem printedSuccessorLetterValue_read_semInput {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Rank a))
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (pa : Option (ParentSpec r))
    (h : D.shape r=.successor ⟨s,hlt⟩ hs pa)
    (e : PrintedAlphabetName D r) (p : PrintedAlphabetName D s) :
    CountableFieldRead (printedSemanticInputDiagrams D)
      (fun x=>printedSuccessorLetterValue D r s hs hlt pa h x e p) := by
  cases e with
  | dummy => exact CountableFieldRead.const _ 0
  | actual _ i => exact printedActualSuccessorRho_read_semInput D L hc r s hs hlt pa h i p
  | marker hq q =>
    let v := Eq.mp (congrArg (PrintedAlphabetName D)
      (printedMarkerFromSuccessor_predecessor D r s hs hlt pa h hq)) q
    have hra := (printedSameNameBit_read_semInput D L hc p v).map (fun b => if b then (1 : ℕ) else 0)
    have e : (fun x => printedSuccessorLetterValue D r s hs hlt pa h x (.marker hq q) p) =
        (fun b => if b then (1 : ℕ) else 0) ∘ (fun x => decide (AlphabetNameEq D x x p v)) := by
      funext x
      by_cases h' : AlphabetNameEq D x x p v <;> simp [printedSuccessorLetterValue,v] at h' ⊢ <;> simp_all
    rw [e]
    exact hra


theorem printedSuccessorWordProfile_read_semInput {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Rank a))
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (pa : Option (ParentSpec r))
    (h : D.shape r=.successor ⟨s,hlt⟩ hs pa)
    (word : List (PrintedAlphabetName D r)) (tests : List (PrintedAlphabetName D s)) :
    CountableFieldRead (printedSemanticInputDiagrams D)
      (fun x => printedSuccessorWordProfile D r s hs hlt pa h x word tests) := by
  unfold printedSuccessorWordProfile
  exact CountableFieldRead.listMap
    (fun e : PrintedAlphabetName D r => (CountableFieldRead.const (printedSemanticInputDiagrams D) e.successorTag).pair
      (CountableFieldRead.listMap (printedSuccessorLetterValue_read_semInput D L hc r s hs hlt pa h e) tests))
    word


theorem printedSemanticKeyPositions_read_semInput {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Rank a)) {s : Rank a} (key : PrintedAlphabetName D s)
    (tests : List (PrintedAlphabetName D s)) :
    CountableFieldRead (printedSemanticInputDiagrams D) (fun x => printedSemanticKeyPositions D x key tests) := by
  let rd (q : PrintedAlphabetName D s × ℕ) (x : Diagram D) :=
    (decide (AlphabetNameEq D x x key q.1),q.2)
  have hrd (q : PrintedAlphabetName D s × ℕ) :
      CountableFieldRead (printedSemanticInputDiagrams D) (rd q) :=
    (printedSameNameBit_read_semInput D L hc key q.1).pair (CountableFieldRead.const _ q.2)
  let keep (q : List (Bool × ℕ)) := (q.filter Prod.fst).map Prod.snd
  have h := (CountableFieldRead.listMap hrd tests.zipIdx).map keep
  have eqn (l : List (PrintedAlphabetName D s × ℕ)) (x : Diagram D) :
      keep (l.map (fun q => rd q x)) =
        (l.filter (fun q => decide (AlphabetNameEq D x x key q.1))).map Prod.snd := by
    induction l with
    | nil => rfl
    | cons q l ih =>
      by_cases h : AlphabetNameEq D x x key q.1 <;>
        simp [keep,rd,h,List.filter_map] at ih ⊢ <;> exact ih
  have he : keep ∘ (fun x => tests.zipIdx.map (fun q => rd q x)) =
      (fun x => printedSemanticKeyPositions D x key tests) := funext (eqn tests.zipIdx)
  rwa [he] at h


theorem printedLiteralRestriction_read_semInput {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Rank a))
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (pa : Option (ParentSpec r))
    (h : D.shape r=.successor ⟨s,hlt⟩ hs pa)
    (b : PrintedLiteralSuccessorFields D r s) (U : List (PrintedAlphabetName D s)) :
    CountableFieldRead (printedSemanticInputDiagrams D)
      (fun x => printedLiteralRestriction D r s hs hlt pa h x b U) := by
  let wp := fun (word : List (PrintedAlphabetName D r)) (x : Diagram D) =>
    printedSuccessorWordProfile D r s hs hlt pa h x word U
  have T := fun t : PrintedAlphabetName D s × ℕ × List (PrintedAlphabetName D r) =>
    (printedSemanticKeyPositions_read_semInput D L hc t.1 U).pair
      ((CountableFieldRead.const (printedSemanticInputDiagrams D) t.2.1).pair
       (printedSuccessorWordProfile_read_semInput D L hc r s hs hlt pa h t.2.2 U))
  have H := (CountableFieldRead.const (printedSemanticInputDiagrams D) b.1).pair
    ((CountableFieldRead.const (printedSemanticInputDiagrams D) b.2.1).pair
      ((printedSuccessorWordProfile_read_semInput D L hc r s hs hlt pa h b.2.2.1 U).pair
        ((printedSuccessorWordProfile_read_semInput D L hc r s hs hlt pa h b.2.2.2.1 U).pair
          ((CountableFieldRead.listMap T b.2.2.2.2).map
            (fun t => t.filter (fun t => !t.1.isEmpty))))))
  exact H


theorem printedLiteralRestriction_variable_read_semInput {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Rank a))
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (pa : Option (ParentSpec r))
    (h : D.shape r=.successor ⟨s,hlt⟩ hs pa)
    (b : Diagram D→PrintedLiteralSuccessorFields D r s) (U : Diagram D→List (PrintedAlphabetName D s))
    (hb : CountableFieldRead (printedSemanticInputDiagrams D) b)
    (hU : CountableFieldRead (printedSemanticInputDiagrams D) U) :
    CountableFieldRead (printedSemanticInputDiagrams D)
      (fun x => printedLiteralRestriction D r s hs hlt pa h x (b x) (U x)) := by
  have : Countable (Rank a) := hc
  exact (hb.pair hU).bind (fun p => printedLiteralRestriction_read_semInput D L hc r s hs hlt pa h p.1 p.2)


theorem renderedPrintedOutput_readField_semInput {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r : Rank a) (i : ℕ) :
    CountableFieldRead (printedSemanticInputDiagrams (printedDiagramSpec S))
      (fun x => renderedPrintedOutput S hc E x r i) :=
  CountableFieldRead.of_fixed_on _ (renderedPrintedOutput_borel_fibres S hc E r i)
    (fun x y => renderedPrintedOutput_const_on_generic_semInput S hc E x.2 y.2 r i)


theorem printedLiteralSuccessorFields_at_read_semInput {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r s : Rank a)
    (p : Option (ParentSpec r)) (i : ℕ) :
    CountableFieldRead (printedSemanticInputDiagrams (printedDiagramSpec S))
      (fun x => printedLiteralSuccessorFields_at S hc E r s p x i) := by
  have : Countable (Rank a) := hc
  let D := printedDiagramSpec S
  let slot := (printedDiagramAddressData S).atlas.slot r i
  let B := fun x => successorBodyRoster D L hc s r (E.read s) (E.read r) x slot
  have hB : CountableFieldRead (printedSemanticInputDiagrams D) B :=
    CountableFieldRead.of_fixed_on _
      (successorBodyRoster_borel_fibres D L hc s r (E.read s) (E.read r) slot)
      (fun x y => successorBodyRoster_constant_on_generic_semInput D L hc s r (E.read s) (E.read r) x.2 y.2 slot)
  let mk (b : NumberedSuccessorBody) (q : List ℕ × List (PrintedAlphabetName D r)) :
      PrintedLiteralSuccessorFields D r s :=
    (b.1,q.1,q.2,b.2.1.map (E.read r),b.2.2.map (fun t => (E.read s t.1,t.2.1,t.2.2.map (E.read r))))
  cases p with
  | none =>
    exact hB.map (fun b => mk b ([],[]))
  | some p =>
    let f (v : PrintedRenderedOutput D p.rank.1) :=
      (v.label,v.word.map (fun e=>printedNameLift D p.rank.1 e r p.rank.2.le))
    exact (hB.pair ((renderedPrintedOutput_readField_semInput S hc E p.rank.1 (p.parent i)).map f)).map
      (fun z => mk z.1 z.2)


theorem printedCorpusSuccessorBit_read_semInput {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (i j : ℕ) :
    CountableFieldRead (printedSemanticInputDiagrams (printedDiagramSpec S))
      (fun x => printedCorpusSuccessorBit S hc E T r s hs hlt p h x i j) := by
  have : Countable (Rank a) := hc
  let D := printedDiagramSpec S
  have hU := renderedPrintedOutput_readField_semInput S hc E s j
  have hB := printedLiteralSuccessorFields_at_read_semInput S hc E r s p i
  exact (hU.pair hB).bind (fun ub =>
    (printedLiteralRestriction_read_semInput D L hc r s hs hlt p h ub.2 ub.1.word).map (T r ub.1.label))


theorem printedCorpusSuccessorRow_continuous_generic_semInput {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p) (i : ℕ) :
    ContinuousOn (fun x j => printedCorpusSuccessorBit S hc E T r s hs hlt p h x i j)
      (printedSemanticInputDiagrams (printedDiagramSpec S)) :=
  continuousOn_iff_continuous_domRestrict.mpr (continuous_pi fun j =>
    continuous_discrete_rng.mpr (fun b =>
      (printedCorpusSuccessorBit_read_semInput S hc E T r s hs hlt p h i j).c b |>.2))


theorem printedCorpusBottom_continuous_generic_semInput {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : PrintedBottomWordCode) (r : Rank a) (hr : r.1=0)
    (h : (printedDiagramSpec S).shape r=.base hr) (i : ℕ) :
    ContinuousOn (fun x => printedCorpusBottom S hc E Q r hr h x i)
      (printedSemanticInputDiagrams (printedDiagramSpec S)) := by
  let D := printedDiagramSpec S
  let G := printedSemanticInputDiagrams D
  by_cases he : G.Nonempty
  · obtain ⟨a,ha⟩ := he
    let b := printedWordBodyRoster D L hc (E.read r) Unit a i
    refine (printedBottomBodyReal_continuous S E Q r hr h b).continuousOn.congr (fun x hx => ?_)
    unfold printedCorpusBottom
    rw [printedWordBodyRoster_constant_on_generic_semInput D L hc (E.read r) Unit hx ha i]
  · have hz : G=∅ := not_nonempty_iff_eq_empty.mp he
    rw [show printedSemanticInputDiagrams (printedDiagramSpec S)=∅ from hz]
    exact continuousOn_empty _


theorem printedMasterCorpus_continuous_generic_semInput {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : PrintedBottomWordCode) (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (R : ∀ r : Rank a, IsSuccLimit r.1 → Diagram (printedDiagramSpec S) → ℕ → ℕ → ℕ)
    (hR : ∀ r hr i, Continuous (fun x : printedSemanticInputDiagrams (printedDiagramSpec S) => R r hr x.1 i)) :
    ContinuousOn (printedMasterCorpus S hc E Q T R) (printedSemanticInputDiagrams (printedDiagramSpec S)) := by
  refine continuousOn_iff_continuous_domRestrict.mpr (continuous_pi fun r=>continuous_pi fun i=>?_)
  have hC (c : Shape r) (h : (printedDiagramSpec S).shape r=c) :
      Continuous (fun x : printedSemanticInputDiagrams (printedDiagramSpec S) =>
        printedMasterCorpusEntry S hc E Q T R r c h x.1 i) := by
    cases c with
    | base hr =>
      exact continuousOn_iff_continuous_domRestrict.mp
        (printedCorpusBottom_continuous_generic_semInput S hc E Q r hr h i)
    | successor q hr pa =>
      exact continuousOn_iff_continuous_domRestrict.mp
        (printedCorpusSuccessorRow_continuous_generic_semInput S hc E T r q.1 hr q.2 pa h i)
    | limit hr _ _ => exact hR r hr i
  exact hC _ rfl


theorem printedActualLimitPrefix_read_semInput {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (r : Rank a) (hr : IsSuccLimit r.1) (i n : ℕ) :
    CountableFieldRead (printedSemanticInputDiagrams (printedDiagramSpec S)) (printedActualLimitPrefix S r hr i n) := by
  have hm : Measurable (printedActualLimitPrefix S r hr i n) :=
    (prefixRead_measurable n (S.words r n)).comp
      ((printedShapeCast_measurable (scheduleShape_limit S r hr)).comp
        ((measurable_pi_apply i).comp (measurable_pi_apply r)))
  have hp : Continuous (prefixRead n (S.words r n)) :=
    (continuous_of_discreteTopology (f:=S.words r n)).comp
      (continuous_pi fun j : Fin (n+1) => continuous_apply j.1)
  have hi : Continuous (fun x : Diagram (printedDiagramSpec S) => x r i) :=
    (continuous_apply i).comp (continuous_apply r)
  have hc : Continuous (printedActualLimitPrefix S r hr i n) :=
    hp.comp ((printedShapeCast_continuous (scheduleShape_limit S r hr)).comp hi)
  exact ⟨fun n=>hm (measurableSet_singleton n),fun n=>(isClopen_discrete {n}).preimage
    (hc.comp continuous_subtype_val)⟩


theorem printedDirectLimitCoordinate_read_semInput {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (r : Rank a) (hr : IsSuccLimit r.1)
    (n : ℕ) (e : PrintedAlphabetName (printedDiagramSpec S) r) :
    CountableFieldRead (printedSemanticInputDiagrams (printedDiagramSpec S))
      (printedDirectLimitCoordinate S hc r hr n e) := by
  have : Countable (Rank a) := hc
  cases e with
  | dummy => exact CountableFieldRead.const _ _
  | actual _ i =>
    exact (printedActualLimitPrefix_read_semInput S r hr i n).map (PrintedAlphabetName.actual _)
  | marker ht p =>
    exact CountableFieldRead.const _ _


theorem printedDirectLimitWordNumbers_read_semInput {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r : Rank a) (hr : IsSuccLimit r.1)
    (w : List ℕ) (n : ℕ) :
    CountableFieldRead (printedSemanticInputDiagrams (printedDiagramSpec S))
      (printedDirectLimitWordNumbers S hc E r hr w n) := by
  have : Countable (Rank a) := hc
  let G := printedSemanticInputDiagrams (printedDiagramSpec S)
  let t := (scheduleLadder L r hr n).1
  have H (v : ℕ) (j : Fin (n+1)) :
      CountableFieldRead G (fun x =>
        printedFirstNameIndex (printedDiagramSpec S) L hc E x
          (printedNameLift _ (scheduleLadder L r hr j.1).1
            (printedDirectLimitCoordinate S hc r hr j.1 (E.read r v) x)
            t (printedRungRank_le (L:=L) r hr (Nat.le_of_lt_succ j.2)))) := by
    exact (printedDirectLimitCoordinate_read_semInput S hc r hr j.1 (E.read r v)).bind (fun d =>
      printedFirstNameIndex_read_semInput (printedDiagramSpec S) L hc E
        (printedNameLift _ (scheduleLadder L r hr j.1).1 d t
          (printedRungRank_le (L:=L) r hr (Nat.le_of_lt_succ j.2))))
  have h (v : ℕ) : CountableFieldRead G (fun x => List.ofFn (fun j : Fin (n+1) =>
    printedFirstNameIndex (printedDiagramSpec S) L hc E x
      (printedNameLift _ (scheduleLadder L r hr j.1).1
        (printedDirectLimitCoordinate S hc r hr j.1 (E.read r v) x) t
        (printedRungRank_le (L:=L) r hr (Nat.le_of_lt_succ j.2))))) := by
    simpa only [List.ofFn_eq_map] using CountableFieldRead.listMap (H v) (List.finRange (n+1))
  exact (CountableFieldRead.listMap h w).map List.flatten


theorem printedDirectLimitRequest_read_semInput {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r : Rank a) (hr : IsSuccLimit r.1)
    (b : NumberedWordBody (List ℕ)) (n : ℕ) :
    CountableFieldRead (printedSemanticInputDiagrams (printedDiagramSpec S))
      (printedDirectLimitRequest S hc tag E r hr b n) := by
  unfold printedDirectLimitRequest
  by_cases h : n<b.1.length
  · simp only [dite_eq_left h]
    exact CountableFieldRead.const _ _
  · simp only [dite_eq_right h]
    exact (printedDirectLimitWordNumbers_read_semInput S hc E r hr b.2.2 n).map (fun word=>
      (Sum.inr (printedDirectStartNumber b.1.length b.2.1 n
        (b.2.2.map (fun v=>printedStableLimitTag tag (E.read r v))),word,[]) : ℕ ⊕ NumberedSuccessorBody))


theorem printedDirectCorpusLimitPath_digit_read_semInput {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r : Rank a) (hr : IsSuccLimit r.1)
    (i n : ℕ) :
    CountableFieldRead (printedSemanticInputDiagrams (printedDiagramSpec S))
      (fun x => printedDirectCorpusLimitPath S hc tag E r hr x i n) := by
  let D := printedDiagramSpec S
  let G := printedSemanticInputDiagrams D
  let body (x : Diagram D) := printedWordBodyRoster D L hc (E.read r) (List ℕ) x i
  have hB : CountableFieldRead G body := CountableFieldRead.of_fixed_on _
    (printedWordBodyRoster_borel_fibres D L hc (E.read r) (List ℕ) i)
    (fun x y=>printedWordBodyRoster_constant_on_generic_semInput D L hc (E.read r) _ x.2 y.2 i)
  let query (x : Diagram D) := printedDirectLimitRequest S hc tag E r hr (body x) n x
  have hQ : CountableFieldRead G query := hB.bind (fun b=>printedDirectLimitRequest_read_semInput S hc tag E r hr b n)
  let t := (scheduleLadder L r hr n).1
  let s := (actualAddressRung_predecessor S r hr n).1
  let row j := fun x : Diagram D => successorBodyRoster D L hc s t (E.read s) (E.read t) x j
  have hR (j : ℕ) : CountableFieldRead G (row j) := CountableFieldRead.of_fixed_on _
    (successorBodyRoster_borel_fibres D L hc s t (E.read s) (E.read t) j)
    (fun x y => successorBodyRoster_constant_on_generic_semInput D L hc s t (E.read s) (E.read t) x.2 y.2 j)
  have hT (j : ℕ) : CountableFieldRead G
      (fun x=>decide (printedDirectLimitRequest_test S hc E r hr n x (query x) j)) := by
    refine hQ.bind (g:=fun Q x=>decide (printedDirectLimitRequest_test S hc E r hr n x Q j)) (fun q=>?_)
    cases q with
    | inl v =>
      convert CountableFieldRead.const G (decide (j=v)) using 1
      funext x
      change @decide (j=v) (Classical.propDecidable _) = @decide (j=v) (instDecidableEqNat _ _)
      exact congrArg (@decide (j=v)) (Subsingleton.elim _ _)
    | inr b =>
      convert (hR j).map (fun b' => decide (b'=b)) using 1
      funext x
      change @decide (row j x=b) (Classical.propDecidable _) = decide (row j x=b)
      exact congrArg (@decide (row j x=b)) (Subsingleton.elim _ _)
  constructor
  · intro j
    have h : {x : Diagram D | printedDirectCorpusLimitPath S hc tag E r hr x i n=j} =
        {x : Diagram D | decide (printedDirectLimitRequest_test S hc E r hr n x (query x) j)=true} := by
      ext x
      simp only [mem_ofPred_eq,decide_eq_true_eq]
      exact printedDirectCorpusLimitPath_digit_iff S hc tag E r hr x i n j
    rw [h]
    exact (hT j).b true
  · intro j
    have h : {x : G | printedDirectCorpusLimitPath S hc tag E r hr x.1 i n=j} =
        {x : G | decide (printedDirectLimitRequest_test S hc E r hr n x.1 (query x.1) j)=true} := by
      ext x
      simp only [mem_ofPred_eq,decide_eq_true_eq]
      exact printedDirectCorpusLimitPath_digit_iff S hc tag E r hr x.1 i n j
    rw [h]
    exact (hT j).c true


theorem printedDirectCorpusLimitPath_continuous_generic_semInput {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r : Rank a) (hr : IsSuccLimit r.1)
    (i : ℕ) : Continuous (fun x : printedSemanticInputDiagrams (printedDiagramSpec S) =>
      printedDirectCorpusLimitPath S hc tag E r hr x.1 i) :=
  continuous_pi (fun n => continuous_discrete_rng.mpr (fun j =>
    (printedDirectCorpusLimitPath_digit_read_semInput S hc tag E r hr i n).c j |>.2))


theorem printedConcreteMasterCorpus_regular_semInput {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : PrintedBottomWordCode) (T : Rank a→List ℕ→PrintedRestrictionCode→Bool) :
    Measurable (printedConcreteMasterCorpus S hc tag E Q T) ∧
      ContinuousOn (printedConcreteMasterCorpus S hc tag E Q T)
        (printedSemanticInputDiagrams (printedDiagramSpec S)) :=
  ⟨printedMasterCorpus_measurable S hc E Q T _ (printedDirectCorpusLimitPath_measurable S hc tag E),
    printedMasterCorpus_continuous_generic_semInput S hc E Q T _ (printedDirectCorpusLimitPath_continuous_generic_semInput S hc tag E)⟩


theorem reserveReadyBottomBody_read_semInput {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Iio a)) {r : Rank a} (E : PrintedAlphabetEnumerators D)
    (q : ℕ ⊕ ℕ) :
    CountableFieldRead (printedSemanticInputDiagrams D) (fun x => reserveReadyBottomBody D L hc E (r:=r) x q) := by
  cases q with
  | inl m => exact CountableFieldRead.const _ _
  | inr n =>
    let active := ordinaryBottomCode D L hc E (r:=r)
    let ub := ordinaryBottomCode_unbounded D L hc E (r:=r)
    have hRead : CountableFieldRead (printedSemanticInputDiagrams D)
        (fun x => activeRosterIndex active ub x n) := by
      apply CountableFieldRead.of_fixed_on
      · intro i
        apply activeRosterIndex_borel_fibres
        intro j
        let b := fixedNumberedWordBodies Unit j
        change MeasurableSet {x | LegalNumberedWordBody D L hc (E.read r) x b ∧ b.2.2 ≠ []}
        exact (LegalNumberedWordBody_borel D L hc (E.read r) b).inter (MeasurableSet.const _)
      · intro x y
        apply activeRosterIndex_eq_of_same_active active ub _ n
        intro j
        simp only [active,ordinaryBottomCode,LegalNumberedWordBody,
          firstAlphabetOccurrence_constant_on_generic_semInput D L hc (E.read r) x.1 y.1 x.2 y.2]
    exact hRead.map (fixedNumberedWordBodies Unit)


theorem reserveReadyBottomIndexEquiv_read_semInput {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Iio a)) {r : Rank a} (E : PrintedAlphabetEnumerators D)
    (i : ℕ) : CountableFieldRead (printedSemanticInputDiagrams D)
      (fun x => reserveReadyBottomIndexEquiv D L hc E (r:=r) x i) := by
  let G := printedSemanticInputDiagrams D
  have hOld : CountableFieldRead G (fun x => printedWordBodyRoster D L hc (E.read r) Unit x i) :=
    CountableFieldRead.of_fixed_on _ (printedWordBodyRoster_borel_fibres D L hc (E.read r) Unit i)
      (fun x y => printedWordBodyRoster_constant_on_generic_semInput D L hc (E.read r) Unit x.2 y.2 i)
  have h (j : ℕ ⊕ ℕ) : CountableFieldRead G (fun x =>
      decide (printedWordBodyRoster D L hc (E.read r) Unit x i =
        reserveReadyBottomBody D L hc E (r:=r) x j)) :=
    (hOld.pair (reserveReadyBottomBody_read_semInput D L hc E (r:=r) j)).map
      (fun p => decide (p.1 = p.2))
  constructor
  · intro j
    convert (h j).b true using 1
    ext x
    simp only [mem_ofPred_eq,decide_eq_true_eq,reserveReadyBottomIndexEquiv_iff]
  · intro j
    convert (h j).c true using 1
    ext x
    simp only [mem_ofPred_eq,decide_eq_true_eq,reserveReadyBottomIndexEquiv_iff]
    rfl


theorem actualReserveReadyReindexing_read_semInput {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Iio a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (r : Rank a) (i : ℕ) :
    CountableFieldRead (printedSemanticInputDiagrams (printedDiagramSpec S))
      (fun x => (actualReserveReadyReindexing S hc E x).perm r i) := by
  by_cases hr : r.1 = 0
  · unfold actualReserveReadyReindexing printedBottomOnlyReindexing
    simp only [hr,ite_true,Equiv.trans_apply]
    exact (reserveReadyBottomIndexEquiv_read_semInput (printedDiagramSpec S) L hc E (r:=r) i).map
      Equiv.natSumNatEquivNat
  · simp only [actualReserveReadyReindexing_other S hc E _ r hr,Equiv.refl_apply]
    exact CountableFieldRead.const _ i


theorem actualReserveReadyReindexing_inverseRead_semInput {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Iio a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (r : Rank a) (i : ℕ) :
    CountableFieldRead (printedSemanticInputDiagrams (printedDiagramSpec S))
      (fun x => ((actualReserveReadyReindexing S hc E x).perm r).symm i) := by
  constructor
  · intro j
    convert (actualReserveReadyReindexing_read_semInput S hc E r j).b i using 1
    ext x
    simp only [mem_ofPred_eq]
    constructor
    · intro he
      simpa only [Equiv.apply_symm_apply] using
        (congrArg ((actualReserveReadyReindexing S hc E x).perm r) he).symm
    · intro he
      simpa only [Equiv.symm_apply_apply] using
        (congrArg ((actualReserveReadyReindexing S hc E x).perm r).symm he).symm
  · intro j
    convert (actualReserveReadyReindexing_read_semInput S hc E r j).c i using 1
    ext x
    simp only [mem_ofPred_eq]
    constructor
    · intro he
      simpa only [Equiv.apply_symm_apply] using
        (congrArg ((actualReserveReadyReindexing S hc E x).perm r) he).symm
    · intro he
      simpa only [Equiv.symm_apply_apply] using
        (congrArg ((actualReserveReadyReindexing S hc E x).perm r).symm he).symm


end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedMasterCorpus_continuous_generic_semInput
#print axioms InvariantsUniversality.Chapter4.Interval.actualReserveReadyReindexing_inverseRead_semInput
