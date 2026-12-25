import IUHeadlineFiberTestsWithStrictness

/-! Coordinate class maxima and intersections in Corollary 4.6.3. -/

universe u v w
namespace InvariantsUniversality.Chapter4.Interval.ForestBounds
open Set MeasureTheory
open InvariantsUniversality.Chapter4.FiberTests
noncomputable section

variable {M : Type v} {N : Type w} {a : M → Ordinal.{u}}
  (P : ∀ m, InstantiatedPrintedIntervalTheorem (a m)) (L : LadderSystem.{u})

abbrev RawSpace := ∀ m, ActualDiagram (P m)

def vectorPrefix (k : M → Ordinal.{u}) (x y : RawSpace P) : Prop :=
  ∀ m, ActualPrefix (P m) (k m) (x m) (y m)

def prefixFamily (j : M → N → Ordinal.{u}) (i : N) : Chapter1.Relation (RawSpace P) :=
  vectorPrefix P (fun m => j m i)

def cuts (j : M → N → Ordinal.{u}) (U : Set N) (m : M) := Chapter1.cut (j m) U

theorem prefix_intersection {j : M → N → Ordinal.{u}} (hj : ∀ m i, j m i ≤ a m)
    (U : Set N) : Chapter1.joint (prefixFamily P j) U = vectorPrefix P (cuts j U) := by
  funext x y
  apply propext
  have hm (m : M) : Chapter1.joint (fun i => ActualPrefix (P m) (j m i)) U =
      ActualPrefix (P m) (cuts j U m) := Chapter1.prefix_joint (actualPrefixChain (P m)) (hj m) U
  constructor
  · intro h m
    rw [←hm]
    exact fun i hi => h i hi m
  · intro h i hi m
    have e := h m
    rw [←hm] at e
    exact e i hi

theorem prefix_equiv (hc : ∀ m, Countable (Iio (a m))) (k : M → Ordinal.{u}) :
    Equivalence (vectorPrefix P k) := by
  have he (m : M) : Equivalence (ActualPrefix (P m) (k m)) :=
    prefixEquivalence (P m).L (hc m) _ _
  exact ⟨fun x m => (he m).refl (x m), fun h m => (he m).symm (h m),
    fun h g m => (he m).trans (h m) (g m)⟩

theorem prefix_measurable [Countable M] (hc : ∀ m, Countable (Iio (a m)))
    (k : M → Ordinal.{u}) :
    MeasurableSet {p : RawSpace P × RawSpace P | vectorPrefix P k p.1 p.2} := by
  have h (m : M) :
      MeasurableSet {p : RawSpace P × RawSpace P | ActualPrefix (P m) (k m) (p.1 m) (p.2 m)} :=
    by
      have ev : Measurable (fun x : RawSpace P => x m) := measurable_pi_apply m
      exact (ev.prodMap ev) (prefixBorel (P m).L (hc m) (printedDiagramSpec (P m).schedule) (k m))
  convert MeasurableSet.iInter h using 1
  ext p
  simp only [mem_iInter, mem_ofPred_eq, vectorPrefix]

theorem space_borel [Countable M] (hc : ∀ m, Countable (Iio (a m))) :
    BorelSpace (RawSpace P) := by
  let _ (m : M) : Countable (Rank (a m)) := hc m
  let _ (m : M) : BorelSpace (ActualDiagram (P m)) := actualDiagramBorel (hc m) (P m)
  let _ (m : M) : PolishSpace (ActualDiagram (P m)) := diagramPolish _
  exact inferInstanceAs (BorelSpace (∀ m, ActualDiagram (P m)))

theorem space_polish [Countable M] (hc : ∀ m, Countable (Iio (a m))) :
    PolishSpace (RawSpace P) := by
  let _ (m : M) : Countable (Rank (a m)) := hc m
  let _ (m : M) : PolishSpace (ActualDiagram (P m)) := diagramPolish _
  exact inferInstanceAs (PolishSpace (∀ m, ActualDiagram (P m)))

/-- Transport the public class maximum to the common representative of each
interval degree. At length zero both representatives are the singleton. -/
private theorem change_interval (A B : LadderSystem.{u}) (d : Ordinal.{u})
    (hd : Countable (Iio d)) :
    Chapter1.Reduces (IntervalCode A d).rel (IntervalCode B d).rel := by
  by_cases h : d = 0
  · rw [IntervalCode, IntervalCode, ite_eq_left h, ite_eq_left h]
    exact ⟨id, measurable_id, fun _ _ => Iff.rfl⟩
  · rw [IntervalCode, IntervalCode, ite_eq_right h, ite_eq_right h]
    exact fsChangeLadders A B d hd

theorem coordinate_maximum (hc : ∀ m, Countable (Iio (a m))) (m : M)
    (s t : Ordinal.{u}) (ht : t ≤ a m) :
    Chapter1.ClassMaximum (ActualPrefix (P m) s) (ActualPrefix (P m) t)
      (IntervalCode L (Chapter1.tail t s)).rel := by
  have h := actualClassMaximum (hc m) (P m) s t ht
  have hd : Countable (Iio (Chapter1.tail t s)) :=
    countableOrdinalDown (hc m) ((Ordinal.sub_le_self t s).trans ht)
  obtain ⟨x, hx⟩ := h.attained
  exact ⟨fun y => (h.everyClass y).trans (change_interval (P m).L L _ hd),
    x, (change_interval L (P m).L _ hd).trans hx⟩

theorem interval_criterion {a b d : Ordinal.{u}} (hc : Countable (Iio a))
    (hb : b ≤ a) (hd : d ≤ a) :
    Chapter1.Reduces (IntervalCode L b).rel (IntervalCode L d).rel ↔ b ≤ d := by
  rcases eq_or_ne b 0 with h | h
  · subst b
    exact ⟨fun _ => zero_le, fun h => intervalCodeMono L (countableOrdinalDown hc hd) h⟩
  · rw [show IntervalCode L b = FS L b from ite_eq_right h]
    exact positiveFS_reduces_interval_iff L hc (fsStrictBelow_of_countable hc L)
      (pos_iff_ne_zero.mpr h) hb hd

end
end InvariantsUniversality.Chapter4.Interval.ForestBounds
