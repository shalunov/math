import IUPrintedComparableOmittedReaderStock
import IUPrintedErasureExpansionComparisonStock

universe u
namespace InvariantsUniversality.Chapter4.Interval.ErasureNames
open Set Function Ordinal MeasureTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
variable {b : Ordinal.{u}} {r : Rank b} [Countable (Rank b)]
variable {H : Set (RawPlacementPresentation b)} {S : Set (Rank b)}

/-- The actual omitted roster is read by the positive intrinsic names of
its members. There is no separate classifier for a chain of rosters. -/
def nameInRoster (D : ErasureReader H r) (x : RawPlacementPresentation b) (n : ℕ)
    (C : SlotRequirements r) : Prop := ∃ i,nameWorks D (repeatedRaw x) i n C

theorem nameInRoster_measurable (D : ErasureReader H r) (n : ℕ) (C : SlotRequirements r) :
    MeasurableSet {x | nameInRoster D x n C} :=
  measurableSet_exists_countable_readout _ (fun i=>(nameWorks_measurable D i n C).preimage repeatedRaw_measurable)

theorem nameInRoster_transport (D : ErasureReader H r) {x y : RawPlacementPresentation b}
    (hPre : HasSameRosterBelow x y r)
    (hLe : PlacementRosterLe x y r) (n : ℕ) {C : SlotRequirements r}
    (h : nameInRoster D x n C) :
    ∃ C',nameInRoster D y n C' ∧
      List.Forall₂ (slotRequestMatch (repeatedRaw x) (repeatedRaw y)) C C' := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := (repeated_rosterLe x y r).mpr hLe i
  obtain ⟨C',hC',hM⟩ := repeated_name_transport hPre D i j n C hj hi
  exact ⟨C',⟨j,hC'⟩,hM⟩

theorem missingRosterLetter_distinguishes (D : ErasureReader H r) {x y : RawPlacementPresentation b}
    (hx : x∈H) (hPre : HasSameRosterBelow x y r) (h : ¬PlacementRosterLe x y r) :
    ∃ n C, nameInRoster D x n C ∧ ∀ C',
      List.Forall₂ (slotRequestMatch (repeatedRaw x) (repeatedRaw y)) C C' →
        ¬nameInRoster D y n C' := by
  have hR : ¬ PlacementRosterLe (repeatedRaw x) (repeatedRaw y) r :=
    fun hh=>h ((repeated_rosterLe x y r).mp hh)
  obtain ⟨i,hi⟩ : ∃ i,∀ j,¬placementLetterEq (repeatedRaw x) (repeatedRaw y) r i j := by
    simpa only [PlacementRosterLe,not_forall,not_exists] using hR
  obtain ⟨n,C,hC⟩ := nameExists D hx i i.unpair.1 (repeatedRaw_sameRoster x ·.1)
    (repeatedRaw_slotOriginal x r i)
  exact ⟨n,C,⟨i,hC⟩,fun C' hM ⟨j,hC'⟩=>
    hi j (repeated_names_separate hPre D i j n hC hC' hM)⟩

structure NameFlagDescription (b : Ordinal.{u}) where
  originalRank : Rank b
  index : ℕ
  destinations : List (RawSlot b)
  shape : ErasureTree (Rank b)

instance : Countable (NameFlagDescription b) :=
  (show Injective (fun d : NameFlagDescription b=>(d.originalRank,d.index,d.destinations,d.shape)) from
    fun a c h=>by cases a; cases c; cases h; rfl).countable

def expandedNameOccurs (D : ErasureReaders H S) (x : RawPlacementPresentation b)
    (d : NameFlagDescription b) (leaves : List (RawSlot b)) : Prop :=
  ∃ hq : d.originalRank∉S,∃ C : SlotRequirements d.originalRank,∃ T : ErasureTree (Rank b),
    targetSlots C=d.destinations ∧ T.shape=d.shape ∧
      nameInRoster (D d.originalRank hq) x d.index C ∧
      expansionValid D x T (.many (sourceSlots C)) ∧
      List.Forall₂ (expansionSlotMatch x x) T.leaves leaves

omit [Countable (Rank b)] in
theorem expansionSlotMatch_refl (x : RawPlacementPresentation b) (p : RawSlot b) :
    expansionSlotMatch x x p p := ⟨rfl,letterEq_refl _ _ _⟩

omit [Countable (Rank b)] in
theorem expansionSlotMatch_flip (x y : RawPlacementPresentation b) {p q : RawSlot b}
    (h : expansionSlotMatch x y p q) : expansionSlotMatch y x q p := by
  obtain ⟨a,i⟩ := p
  obtain ⟨c,j⟩ := q
  change a=c ∧ _ at h
  obtain ⟨rfl,h⟩ := h
  exact ⟨rfl,letterEq_flip _ _ _ _ _ h⟩

omit [Countable (Rank b)] in
theorem expansionSlotMatch_trans (x y z : RawPlacementPresentation b) {p q t : RawSlot b}
    (h : expansionSlotMatch x y p q) (k : expansionSlotMatch y z q t) :
    expansionSlotMatch x z p t := by
  obtain ⟨a,i⟩ := p
  obtain ⟨c,j⟩ := q
  obtain ⟨d,k'⟩ := t
  change a=c ∧ _ at h
  change c=d ∧ _ at k
  obtain ⟨rfl,h⟩ := h
  obtain ⟨rfl,k⟩ := k
  exact ⟨rfl,letterEq_trans _ _ _ _ _ _ _ h k⟩

omit [Countable (Rank b)] in
theorem expansionSlotList_flip (x y : RawPlacementPresentation b) {p q : List (RawSlot b)}
    (h : List.Forall₂ (expansionSlotMatch x y) p q) :
    List.Forall₂ (expansionSlotMatch y x) q p :=
  (h.imp fun _ _ h=>expansionSlotMatch_flip x y h).flip

omit [Countable (Rank b)] in
theorem expansionSlotList_trans (x y z : RawPlacementPresentation b) {p q t : List (RawSlot b)}
    (h : List.Forall₂ (expansionSlotMatch x y) p q) (k : List.Forall₂ (expansionSlotMatch y z) q t) :
    List.Forall₂ (expansionSlotMatch x z) p t :=
  lists_rel_trans (E:=expansionSlotMatch x y) (F:=expansionSlotMatch y z) (G:=expansionSlotMatch x z)
    (fun _ _ _=>expansionSlotMatch_trans x y z) h k

theorem expansionSlotList_measurable (l m : List (RawSlot b)) :
    MeasurableSet {x : RawPlacementPresentation b | List.Forall₂ (expansionSlotMatch x x) l m} := by
  induction l generalizing m with
  | nil => cases m <;> simp
  | cons p l ih =>
    cases m with
    | nil => simp
    | cons q m =>
      have hV : MeasurableSet {x : RawPlacementPresentation b | expansionSlotMatch x x p q} := by
        by_cases he : p.1=q.1
        · simpa [expansionSlotMatch,he] using
            letterEq_measurable repeatedRaw_measurable repeatedRaw_measurable p.1 p.2 q.2
        · simp [expansionSlotMatch,he]
      simp only [List.forall₂_cons]
      exact hV.inter (ih m)

theorem expandedNameOccurs_measurable (D : ErasureReaders H S)
    (d : NameFlagDescription b) (l : List (RawSlot b)) :
    MeasurableSet {x | expandedNameOccurs D x d l} := by
  by_cases hq : d.originalRank∈S
  · simp [expandedNameOccurs,hq]
  · have eq : {x | expandedNameOccurs D x d l} =
      {x | ∃ C : SlotRequirements d.originalRank,∃ T : ErasureTree (Rank b),
        targetSlots C=d.destinations ∧ T.shape=d.shape ∧
          nameInRoster (D d.originalRank hq) x d.index C ∧
          expansionValid D x T (.many (sourceSlots C)) ∧
          List.Forall₂ (expansionSlotMatch x x) T.leaves l} := by
        ext x
        simp [expandedNameOccurs,hq]
    rw [eq]
    refine measurableSet_exists_countable_readout _ fun C=>measurableSet_exists_countable_readout _ fun T=>?_
    by_cases hC : targetSlots C=d.destinations <;> by_cases hT : T.shape=d.shape
    · simp only [hC,hT,true_and]
      exact (nameInRoster_measurable _ _ _).inter
        ((expansionValid_measurable D T _).inter (expansionSlotList_measurable T.leaves l))
    all_goals simp [hC,hT]

omit [Countable (Rank b)] in
theorem expandedNameOccurs_congr (D : ErasureReaders H S) (x : RawPlacementPresentation b)
    (d : NameFlagDescription b) (l m : List (RawSlot b))
    (h : List.Forall₂ (expansionSlotMatch x x) l m) :
    expandedNameOccurs D x d l ↔ expandedNameOccurs D x d m := by
  constructor
  · rintro ⟨hq,C,T,hC,hT,hN,hV,hL⟩
    exact ⟨hq,C,T,hC,hT,hN,hV,expansionSlotList_trans x x x hL h⟩
  · rintro ⟨hq,C,T,hC,hT,hN,hV,hL⟩
    exact ⟨hq,C,T,hC,hT,hN,hV,expansionSlotList_trans x x x hL (expansionSlotList_flip x x h)⟩

end
end InvariantsUniversality.Chapter4.Interval.ErasureNames

#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.missingRosterLetter_distinguishes
#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.expandedNameOccurs_measurable
