import IUPrintedComparableDecoratedRostersStock
import IUPrintedComparableFlagComparisonStock

universe u v
namespace InvariantsUniversality.Chapter4.Interval.ErasureNames
open Set Function Ordinal MeasureTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 4300000
variable {b : Ordinal.{u}} {c : Ordinal.{v}} {S : Set (Rank b)}
variable {H : Set (RawPlacementPresentation b)} [Countable (Rank b)]
variable (e : S ≃o Rank c) (D : ErasureReaders H S)

def sourceFromRetainedSlot (p : RawSlot c) : RawSlot b := ((e.symm p.1).1,p.2)

def nameDecoration : DecorationData c (RawPlacementPresentation b) (NameFlagDescription b) where
  underlying := compressedRaw e D
  sign := fun x a l=>decide (expandedNameOccurs D x a (l.map (sourceFromRetainedSlot e)))

theorem nameDecoration_sign_measurable (a : NameFlagDescription b) (l : List (RawSlot c)) :
    Measurable (fun x=>(nameDecoration e D).sign x a l) :=
  measurable_decide_row (expandedNameOccurs_measurable D a (l.map (sourceFromRetainedSlot e)))

omit [Countable (Rank b)] in
theorem HasSameRosterBelow.self (x : RawPlacementPresentation b) (r : Rank b) :
    HasSameRosterBelow x x r := fun _q=>
  ⟨fun i=>⟨i,letterEq_refl _ _ _⟩,fun i=>⟨i,letterEq_refl _ _ _⟩⟩

omit [Countable (Rank b)] in
theorem HasSameRosterBelow.of_equivalence {x y : RawPlacementPresentation b}
    (h : PlacementEq x y) (r : Rank b) : HasSameRosterBelow x y r := fun q=>
  ⟨(repeated_rosterLe _ _ _).mpr (h q.1).1,(repeated_rosterLe _ _ _).mpr (h q.1).2⟩

omit [Countable (Rank b)] in
theorem HasSameRosterBelow.of_first {x y : RawPlacementPresentation b} {r : Rank b}
    (h : PlacementFirstDifference x y r) : HasSameRosterBelow x y r := fun q=>
  ⟨(repeated_rosterLe _ _ _).mpr (h.1 q.1 q.2).1,(repeated_rosterLe _ _ _).mpr (h.1 q.1 q.2).2⟩

theorem DecorationLeaf.raw_le {t : Rank c} (p : DecorationLeaf t) : (p.raw t).1.1≤t.1 := by
  cases p with
  | inl p => exact p.1.2.le
  | inr i => exact le_rfl

theorem DecorationLeaf.raw_eq_rank_of_layout {t : Rank c} {p q : DecorationLeaf t}
    (h : p.layout=q.layout) : (p.raw t).1=(q.raw t).1 := by
  cases p <;> cases q <;> simp [DecorationLeaf.layout,DecorationLeaf.raw] at h ⊢
  exact congrArg Subtype.val h

theorem compareNameDecoration_leaves {x y : RawPlacementPresentation b} (hx : x∈H) (hy : y∈H)
    (t : Rank c) (h : ∀ q : Rank c,q.1≤t.1→HasSameRosterBelow x y (e.symm q).1)
    {l m : List (DecorationLeaf t)}
    (hM : List.Forall₂ (decorationLeafEq (nameDecoration e D) x y t) l m) :
    List.Forall₂ (expansionSlotMatch x y)
      (l.map (sourceFromRetainedSlot e ∘ DecorationLeaf.raw t))
      (m.map (sourceFromRetainedSlot e ∘ DecorationLeaf.raw t)) := by
  rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff]
  refine hM.imp fun p q hM=>⟨?_,?_⟩
  · exact congrArg (fun s : Rank c=>(e.symm s).1) (DecorationLeaf.raw_eq_rank_of_layout hM.1)
  · exact (compressedLetterEq_iff e D (p.raw t).1 x hx y hy
      (h (p.raw t).1 p.raw_le) (p.raw t).2 (q.raw t).2).mp hM.2

theorem nameDecoration_stable {x : RawPlacementPresentation b} (hx : x∈H) (t : Rank c) :
    StableDecoration (nameDecoration e D) x t := by
  intro a l m h
  have hm := compareNameDecoration_leaves e D hx hx t (fun q _=>HasSameRosterBelow.self x (e.symm q).1) h
  change decide (expandedNameOccurs D x a ((l.map (DecorationLeaf.raw t)).map (sourceFromRetainedSlot e))) =
    decide (expandedNameOccurs D x a ((m.map (DecorationLeaf.raw t)).map (sourceFromRetainedSlot e)))
  rw [List.map_map,List.map_map,Bool.eq_iff_iff]
  simpa only [decide_eq_true_eq] using expandedNameOccurs_congr D x a _ _ hm

variable [Countable (Rank c)] [Nonempty (NameFlagDescription b)]

theorem nameDecoration_measurable : Measurable (decoratedRaw (nameDecoration e D)) :=
  decoratedRaw_measurable _ (compressedRaw_measurable e D) (nameDecoration_sign_measurable e D)

theorem nameDecoration_preserves {x y : RawPlacementPresentation b}
    (hx : x∈H) (hy : y∈H) (h : PlacementEq x y) :
    PlacementEq (decoratedRaw (nameDecoration e D) x) (decoratedRaw (nameDecoration e D) y) := by
  have base (q : Rank c) : PlacementRosterLe ((nameDecoration e D).underlying x)
      ((nameDecoration e D).underlying y) q ∧
    PlacementRosterLe ((nameDecoration e D).underlying y) ((nameDecoration e D).underlying x) q :=
    ⟨(compressedRosterLe_iff e D q hx hy (HasSameRosterBelow.of_equivalence h _)).mpr (h _).1,
      (compressedRosterLe_iff e D q hy hx (HasSameRosterBelow.of_equivalence h _).flip).mpr (h _).2⟩
  intro t
  apply And.intro
  · apply decoratedRosterLe_of_base_and_sign _ _ _ _ (fun q _=>(base q).1)
    intro a l m hM
    have hm := compareNameDecoration_leaves e D hx hy t
      (fun q _=>HasSameRosterBelow.of_equivalence h _) hM
    change decide (expandedNameOccurs D x a ((l.map (DecorationLeaf.raw t)).map (sourceFromRetainedSlot e))) =
      decide (expandedNameOccurs D y a ((m.map (DecorationLeaf.raw t)).map (sourceFromRetainedSlot e)))
    rw [List.map_map,List.map_map,Bool.eq_iff_iff]
    simpa only [decide_eq_true_eq] using expandedNameOccurs_equiv D a _ _ h hm
  · exact decoratedLe_symmetry_over_common_base _ x y t (nameDecoration_stable e D hy t)
      (fun q _=>(base q).2) (by
        apply decoratedRosterLe_of_base_and_sign _ _ _ _ (fun q _=>(base q).1)
        intro a l m hM
        have hm := compareNameDecoration_leaves e D hx hy t
          (fun q _=>HasSameRosterBelow.of_equivalence h _) hM
        change decide (expandedNameOccurs D x a ((l.map (DecorationLeaf.raw t)).map (sourceFromRetainedSlot e))) =
          decide (expandedNameOccurs D y a ((m.map (DecorationLeaf.raw t)).map (sourceFromRetainedSlot e)))
        rw [List.map_map,List.map_map,Bool.eq_iff_iff]
        simpa only [decide_eq_true_eq] using expandedNameOccurs_equiv D a _ _ h hm)

end
end InvariantsUniversality.Chapter4.Interval.ErasureNames

#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.nameDecoration_stable
#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.nameDecoration_preserves
