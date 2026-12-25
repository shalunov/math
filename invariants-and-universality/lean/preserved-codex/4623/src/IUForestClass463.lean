import IUForestDegree463
import IUForestIntervals463

/-! Corollary 4.6.3. The full vector of comparisons is retained in a copy.
The product degree alone suffices to test the conditional rules. -/

universe u v
namespace InvariantsUniversality.Chapter4.Interval.ForestBounds
open Set MeasureTheory
open InvariantsUniversality.Chapter4.FiberTests
noncomputable section

variable {M : Type v} {a : M → Ordinal.{u}}
  (P : ∀ m, InstantiatedPrintedIntervalTheorem (a m)) (L : LadderSystem.{u})

/-- The same map witnesses every biconditional, including for inputs
whose other coordinates vary. The base point selects a single class. -/
def CopyInClass (C : Chapter1.Relation (RawSpace P)) (t b : M → Ordinal.{u}) : Prop :=
  ∃ (p : RawSpace P) (r : ForestSource L b → RawSpace P),
    Measurable r ∧ (∀ x, C p (r x)) ∧ ∀ x y m,
      (IntervalCode L (b m)).rel (x m) (y m) ↔ ActualPrefix (P m) (t m) (r x m) (r y m)

def lengths (s t : M → Ordinal.{u}) (m : M) := Chapter1.tail (t m) (s m)

theorem product_copy (hc : ∀ m, Countable (Iio (a m))) (s t b : M → Ordinal.{u})
    (ht : t ≤ a) (hb : b ≤ lengths s t) :
    CopyInClass P L (vectorPrefix P s) t b := by
  have loc (m : M) : ∃ x, Chapter1.Reduces (IntervalCode L (b m)).rel
      (Chapter1.restrictRel (ActualPrefix (P m) (t m))
        (Chapter1.pointClass (ActualPrefix (P m) (s m)) x)) := by
    obtain ⟨x, hx⟩ := (coordinate_maximum P L hc m (s m) (t m) (ht m)).attained
    have hd : Countable (Iio (lengths s t m)) :=
      countableOrdinalDown (hc m) ((Ordinal.sub_le_self _ _).trans (ht m))
    exact ⟨x, Chapter1.Reduces.trans (intervalCodeMono L hd (hb m)) hx⟩
  choose p f mf hf using loc
  refine ⟨p, fun x m => (f m (x m)).val, measurable_pi_iff.mpr ?_, ?_, ?_⟩
  · exact fun m => measurable_subtype_coe.comp ((mf m).comp (measurable_pi_apply m))
  · exact fun x m => (f m (x m)).property
  · exact fun x y m => hf m (x m) (y m)

/-- The upper bound on each output coordinate on every whole class. -/
def CoordinateUpper (C : Chapter1.Relation (RawSpace P)) (t b : M → Ordinal.{u}) : Prop :=
  ∀ p m, Chapter1.Reduces
    (fun x y : Chapter1.pointClass C p => ActualPrefix (P m) (t m) (x.val m) (y.val m))
    (IntervalCode L (b m)).rel

theorem prefix_coordinate_upper (hc : ∀ m, Countable (Iio (a m))) (s t : M → Ordinal.{u})
    (ht : t ≤ a) :
    CoordinateUpper P L (vectorPrefix P s) t (lengths s t) := by
  intro p m
  obtain ⟨g, mg, hg⟩ :=
    (coordinate_maximum P L hc m (s m) (t m) (ht m)).everyClass (p m)
  let f (x : Chapter1.pointClass (vectorPrefix P s) p) :
      Chapter1.pointClass (ActualPrefix (P m) (s m)) (p m) := ⟨x.val m, x.property m⟩
  have mf : Measurable f := ((measurable_pi_apply m).comp measurable_subtype_coe).subtype_mk
  exact ⟨g ∘ f, mg.comp mf, fun x y => hg (f x) (f y)⟩

/-- Fix all source coordinates except one and project a proposed copy
to that coordinate. Strictness then applies on that one whole class. -/
theorem copy_le_upper (hc : ∀ m, Countable (Iio (a m))) {C : Chapter1.Relation (RawSpace P)}
    {t b d : M → Ordinal.{u}} (hb : b ≤ a) (hd : d ≤ a)
    (h : CopyInClass P L C t b) (hu : CoordinateUpper P L C t d) : b ≤ d := by
  obtain ⟨p, r, mr, hr, he⟩ := h
  intro m
  obtain ⟨f, mf, hf, _⟩ := forestSource_coordinate L b m
  let g (x : (IntervalCode L (b m)).carrier) : Chapter1.pointClass C p :=
    ⟨r (f x), hr (f x)⟩
  have mg : Measurable g := (mr.comp mf).subtype_mk
  apply (interval_criterion L (hc m) (hb m) (hd m)).mp
  refine Chapter1.Reduces.trans ?_ (hu p m)
  refine ⟨g, mg, fun x y => ?_⟩
  simpa only [hf] using he (f x) (f y) m

theorem class_maximum [Countable M] [Nonempty M] (hc : ∀ m, Countable (Iio (a m)))
    (s t : M → Ordinal.{u}) (ht : t ≤ a) :
    Chapter1.ClassMaximum (vectorPrefix P s) (vectorPrefix P t)
      (IntervalCode L (⨆ m, lengths s t m)).rel := by
  have hd (m : M) : Countable (Iio (lengths s t m)) :=
    countableOrdinalDown (hc m) ((Ordinal.sub_le_self _ _).trans (ht m))
  obtain ⟨forward, backward⟩ := forest_interval_product_degree L (lengths s t) hd
  constructor
  · intro p
    choose f mf hf using prefix_coordinate_upper P L hc s t ht p
    refine Chapter1.Reduces.trans ?_ forward
    exact ⟨fun x m => f m x, measurable_pi_iff.mpr mf,
      fun x y => forall_congr' (fun m => hf m x y)⟩
  · obtain ⟨p, r, mr, hr, he⟩ := product_copy P L hc s t (lengths s t) ht le_rfl
    refine ⟨p, backward.trans ?_⟩
    exact ⟨fun x => ⟨r x, hr x⟩, mr.subtype_mk,
      fun x y => forall_congr' (fun m => he x y m)⟩

end
end InvariantsUniversality.Chapter4.Interval.ForestBounds
