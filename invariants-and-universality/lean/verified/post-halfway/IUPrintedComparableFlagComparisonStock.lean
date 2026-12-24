import IUPrintedComparableIntrinsicFlagsStock
import IUPrintedErasureOuterComparisonStock

universe u
namespace InvariantsUniversality.Chapter4.Interval.ErasureNames
open Set Function Ordinal MeasureTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 3400000
variable {b : Ordinal.{u}} {r : Rank b} [Countable (Rank b)]
variable {H : Set (RawPlacementPresentation b)} {S : Set (Rank b)}

theorem expandedNameOccurs_transport (D : ErasureReaders H S)
    {x y : RawPlacementPresentation b} (d : NameFlagDescription b) (l m : List (RawSlot b))
    (hPre : HasSameRosterBelow x y d.originalRank)
    (hLe : PlacementRosterLe x y d.originalRank)
    (hM : List.Forall₂ (expansionSlotMatch x y) l m) (h : expandedNameOccurs D x d l) :
    expandedNameOccurs D y d m := by
  obtain ⟨hq,C,T,hTag,hShape,hName,hT,hTail⟩ := h
  obtain ⟨C',hName',hPair⟩ := nameInRoster_transport (D d.originalRank hq) hPre hLe d.index hName
  obtain ⟨hTag',hPair'⟩ := slotRequestMatch_source_target hPair
  obtain ⟨U,hU,hTS,hL⟩ := expansion_transfer D d.originalRank hPre T
    (.many (sourceSlots C)) (.many (sourceSlots C')) (sourceSlots_below C) hPair' hT
  exact ⟨hq,C',U,hTag'.symm.trans hTag,hTS.symm.trans hShape,hName',hU,
    expansionSlotList_trans y x y (expansionSlotList_flip x y hL) (expansionSlotList_trans x x y hTail hM)⟩

theorem expandedNameOccurs_equiv (D : ErasureReaders H S)
    {x y : RawPlacementPresentation b} (d : NameFlagDescription b) (l m : List (RawSlot b))
    (hAll : PlacementEq x y) (hM : List.Forall₂ (expansionSlotMatch x y) l m) :
    expandedNameOccurs D x d l ↔ expandedNameOccurs D y d m := by
  have hPre : HasSameRosterBelow x y d.originalRank := fun q=>
    ⟨(repeated_rosterLe _ _ _).mpr (hAll q.1).1,(repeated_rosterLe _ _ _).mpr (hAll q.1).2⟩
  exact ⟨expandedNameOccurs_transport D d l m hPre (hAll d.originalRank).1 hM,
    expandedNameOccurs_transport D d m l hPre.flip (hAll d.originalRank).2 (expansionSlotList_flip x y hM)⟩

/-- At an omitted first difference, an actual intrinsic name of a missing
letter expands to a true flag, with no matching true flag on the other
side. Every retained leaf used by the witness precedes the difference. -/
theorem expandedFlag_distinguishes (D : ErasureReaders H S)
    {x y : RawPlacementPresentation b} (hx : x∈H) (hq : r∉S)
    (hPre : HasSameRosterBelow x y r) (h : ¬PlacementRosterLe x y r) :
    ∃ d : NameFlagDescription b,∃ l : List (RawSlot b),d.originalRank=r ∧
      (∀ p∈l,p.1∈S ∧ p.1.1<r.1) ∧
      expandedNameOccurs D x d l ∧
      ∀ m,List.Forall₂ (expansionSlotMatch x y) l m→¬expandedNameOccurs D y d m := by
  obtain ⟨n,C,hName,hNo⟩ := missingRosterLetter_distinguishes (D r hq) hx hPre h
  obtain ⟨T,hT⟩ := expansionForest_exists D x (sourceSlots C) (fun p _=>
      expansionTerm_exists D hx p.1 p.2)
  let d : NameFlagDescription b := ⟨r,n,targetSlots C,T.shape⟩
  refine ⟨d,T.leaves,rfl,expansionValid_leaves D r T _ hT (sourceSlots_below C),
    ⟨hq,C,T,rfl,rfl,hName,hT,lists_rel_refl (expansionSlotMatch_refl x) _⟩,?_⟩
  rintro m hm ⟨hr,C',U,hTag,hShape,hName',hU,hLeaf⟩
  have hAligned := expansionSlotList_trans x y y hm (expansionSlotList_flip y y hLeaf)
  have hE := expansion_detect D r hPre T U (.many (sourceSlots C)) (.many (sourceSlots C'))
    (sourceSlots_below C) hT hU hShape.symm hAligned
  exact hNo C' (source_target_slotRequestMatch hTag.symm hE) hName'

theorem omittedFlags_smooth (D : ErasureReaders H (∅ : Set (Rank b))) :
    ∃ f : RawPlacementPresentation b→Cantor.carrier, Measurable f ∧
      ∀ x∈H,∀ y∈H,PlacementEq x y ↔ f x=f y := by
  obtain ⟨e,he⟩ := exists_surjective_nat (Option (NameFlagDescription b))
  let f (x : RawPlacementPresentation b) (n : ℕ) : Bool :=
    match e n with
    | none=>false
    | some d=>decide (expandedNameOccurs D x d [])
  have hf : Measurable f := by
    refine Measurable.of_eval fun n=>?_
    unfold f
    cases e n with
    | none=>exact measurable_const
    | some d=>
      have eq : (fun x=>decide (expandedNameOccurs D x d [])) =
          {x | expandedNameOccurs D x d []}.piecewise (fun _=>true) (fun _=>false) := by
        funext x
        by_cases h : expandedNameOccurs D x d [] <;> simp [Set.piecewise,h]
      rw [eq]
      exact Measurable.piecewise (expandedNameOccurs_measurable D d []) measurable_const measurable_const
  refine ⟨f,hf,fun x hx y hy=>?_⟩
  constructor
  · intro h
    funext n
    unfold f
    cases e n with
    | none=>rfl
    | some d=> exact Bool.eq_iff_iff.mpr (by
        simpa only [decide_eq_true_eq] using expandedNameOccurs_equiv D d [] [] h List.Forall₂.nil)
  · intro h
    by_contra hn
    obtain ⟨q,hQ⟩ := placementFirstDifference_exists hn
    have hPre : HasSameRosterBelow x y q := fun t=>
      ⟨(repeated_rosterLe _ _ _).mpr (hQ.1 _ t.2).1,(repeated_rosterLe _ _ _).mpr (hQ.1 _ t.2).2⟩
    have get {z w : RawPlacementPresentation b}
        (hz : z∈H) (hZW : HasSameRosterBelow z w q) (hNeg : ¬PlacementRosterLe z w q) :
        f z≠f w := by
      obtain ⟨d,l,_,hL,hZ,hW⟩ := expandedFlag_distinguishes D hz (by simp) hZW hNeg
      have eL : l=[] := by
        cases l with
        | nil => rfl
        | cons p l => exact False.elim ((hL p List.mem_cons_self).1)
      subst l
      have hw := hW [] List.Forall₂.nil
      obtain ⟨n,hn⟩ := he (some d)
      intro heq
      have ht := congrFun heq n
      simp [f,hn,hZ,hw] at ht
    by_cases hxLe : PlacementRosterLe x y q
    · exact (get hy hPre.flip (fun h=>hQ.2 ⟨hxLe,h⟩)) h.symm
    · exact (get hx hPre hxLe) h

theorem comparableDifferences_empty_smooth (hH : AnalyticSet H)
    (h : ∀ x∈H,∀ y∈H,∀ (q : Rank b), PlacementFirstDifference x y q →
      PlacementRosterLe x y q ∨ PlacementRosterLe y x q) :
    ∃ f : RawPlacementPresentation b→Cantor.carrier, Measurable f ∧
      ∀ x∈H,∀ y∈H,PlacementEq x y ↔ f x=f y :=
  omittedFlags_smooth (fun q _=>(omittedReader_of_chain hH
    (fixedPrefixChain_of_comparable H q (fun x hx y hy=>h x hx y hy q))).some)

end
end InvariantsUniversality.Chapter4.Interval.ErasureNames

#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.expandedFlag_distinguishes
#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.comparableDifferences_empty_smooth
