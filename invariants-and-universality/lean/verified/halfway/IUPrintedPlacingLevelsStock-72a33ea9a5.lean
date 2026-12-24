import PrintedAnchoredPlacementLiteralSource

namespace InvariantsUniversality.Chapter4.Interval
open Set Filter Function MeasureTheory Order Ordinal
noncomputable section
universe u

/-- Lemma 4.5.6 in the original raw record arrays. Besides the first
difference, the same map compares all prefixes, hence is a genuine
reduction on the whole presentation. -/
theorem printed_placing_levels_4_5_6
    {a b : Ordinal.{u}} {L : LadderSystem.{u}} (S : PrintedSchedule L a)
    (hc : Countable (Iio a)) (put : Rank b→Rank a) (hi : StrictMono put)
    (hSucc : ∀ q : Rank b,0<q.1 → (put q).1 ∈ range (Order.succ : Ordinal.{u}→Ordinal.{u})) :
    ∃ f : RawPlacementPresentation b→Diagram (printedDiagramSpec S),
      Measurable f ∧
      (∀ x y (c : Ordinal.{u}),Prefix (printedDiagramSpec S) c (f x) (f y) ↔
        ∀ q : Rank b,(put q).1<c → PlacementRosterLe x y q ∧ PlacementRosterLe y x q) ∧
      (∀ x y,Prefix (printedDiagramSpec S) a (f x) (f y) ↔
        ∀ q : Rank b,PlacementRosterLe x y q ∧ PlacementRosterLe y x q) ∧
      ∀ x y (q : Rank b),PlacementFirstDifference x y q →
        Prefix (printedDiagramSpec S) (put q).1 (f x) (f y) ∧
          ¬ (RawRosterLe (printedDiagramSpec S) (f x) (f y) (put q) ∧
             RawRosterLe (printedDiagramSpec S) (f y) (f x) (put q)) ∧
          (RawRosterLe (printedDiagramSpec S) (f x) (f y) (put q) ↔ PlacementRosterLe x y q) ∧
          (RawRosterLe (printedDiagramSpec S) (f y) (f x) (put q) ↔ PlacementRosterLe y x q) := by
  let _ : Countable (Rank a) := hc
  let _ : Countable (Rank b) := hi.injective.countable
  let D := printedDiagramSpec S
  let pre : RawPrefix D 0 := fun r=>False.elim (not_lt_zero r.property)
  let base := completeRawPrefix D pre
  have good : goodAnchoring D 0 base :=
    goodAnchoring_of_distinctRawPrefix L hc D base (fun _ hr=>False.elim (not_lt_zero hr))
  have hLower (q : Rank b) : 0≤(put q).1 := zero_le
  have hPath (q : Rank b) (hq : 0<q.1) (hL : IsSuccLimit (put q).1) : q∈(∅ : Set (Rank b)) := by
    obtain ⟨r,hr⟩ := hSucc q hq
    exact False.elim (not_isSuccLimit_succ r (hr.symm ▸ hL))
  let B := printedPlacementAlphabet S hc put hi hLower ∅ hPath
  let aug (x : RawPlacementPresentation b) : RawAugmentedPlacement b := (x,fun _ _=>(0,fun _=>0))
  have mAug : Measurable aug := measurable_id.prodMk measurable_const
  have he (x : RawPlacementPresentation b) : interpretedPlacement ∅ (aug x)=x := by
    funext q i P
    simp [interpretedPlacement,aug]
  let f := B.place base good ∘ aug
  have hCut (x y : RawPlacementPresentation b) (c : Ordinal.{u}) :
      Prefix D c (f x) (f y) ↔
        ∀ q : Rank b,(put q).1<c → PlacementRosterLe x y q ∧ PlacementRosterLe y x q := by
    simpa only [f,Function.comp_apply,he] using
      (printed_anchored_placement_literal_cut S hc put hi hLower ∅ hPath pre good (aug x) (aug y) c)
  refine ⟨f,(B.place_measurable base good).comp mAug,hCut,fun x y=>?_,?_⟩
  · exact (hCut x y a).trans ⟨fun h q=>h q (put q).property,fun h q _=>h q⟩
  · intro x y q h
    have hh : PlacementFirstDifference (interpretedPlacement ∅ (aug x))
        (interpretedPlacement ∅ (aug y)) q := by
      rwa [he,he]
    have hBefore (r : Rank a) (hr : r.1<(put q).1) (_ : 0≤r.1) :
        B.symbolsLe (aug x) (aug y) r ∧ B.symbolsLe (aug y) (aug x) r :=
      scheduledAlphabet_before_first put hi hh r hr
    obtain ⟨hP,hX,hY⟩ := B.first_difference_transport base good L hc (aug x) (aug y)
      (put q) (hLower q) hBefore
    obtain ⟨hx,hy⟩ := scheduledAlphabet_at_first put hi hh
    have hx' := hX.trans hx
    have hy' := hY.trans hy
    rw [he,he] at hx' hy'
    exact ⟨hP,fun e=>h.2 ⟨hx'.mp e.1,hy'.mp e.2⟩,hx',hy'⟩

#print axioms printed_placing_levels_4_5_6
end
end InvariantsUniversality.Chapter4.Interval
