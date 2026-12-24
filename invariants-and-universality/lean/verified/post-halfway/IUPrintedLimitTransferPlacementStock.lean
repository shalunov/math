import PrintedAnchoredPlacementLiteralSource

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order MeasureTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000

/-- The placement arm of Lemma 4.5.9: one may send a source rank
with actual typed path terms to a nonzero limit. The same map
preserves every cut, first difference, and both roster inclusions.
At other positive source ranks the placement remains successor. -/
theorem printed_limit_transfer_placement_4_5_9
    {a b : Ordinal.{u}} {L : LadderSystem.{u}} (S : PrintedSchedule L a)
    (hc : Countable (Iio a)) (put : Rank b→Rank a) (hi : StrictMono put)
    (β : Rank b) (schema : ∀ q : Rank b,ℕ→ℕ→Option (Before q))
    (hSucc : ∀ q : Rank b,q≠β→0<q.1→
      (put q).1∈range (Order.succ : Ordinal.{u}→Ordinal.{u})) :
    ∃ f : LiteralTypedPlacementSource schema ({β} : Set (Rank b))→Diagram (printedDiagramSpec S),
      Measurable f ∧
      (∀ x y (t : Ordinal.{u}),Prefix (printedDiagramSpec S) t (f x) (f y) ↔
        ∀ q : Rank b,(put q).1<t→
          LiteralSourceRosterLe schema {β} x y q ∧ LiteralSourceRosterLe schema {β} y x q) ∧
      (∀ x y,Prefix (printedDiagramSpec S) a (f x) (f y) ↔
        ∀ q : Rank b,LiteralSourceRosterLe schema {β} x y q ∧ LiteralSourceRosterLe schema {β} y x q) ∧
      (∀ x y (q : Rank b),LiteralSourceFirstDifference schema {β} x y q→
        Prefix (printedDiagramSpec S) (put q).1 (f x) (f y) ∧
          ¬(RawRosterLe (printedDiagramSpec S) (f x) (f y) (put q) ∧
            RawRosterLe (printedDiagramSpec S) (f y) (f x) (put q)) ∧
          (RawRosterLe (printedDiagramSpec S) (f x) (f y) (put q) ↔
            LiteralSourceRosterLe schema {β} x y q) ∧
          (RawRosterLe (printedDiagramSpec S) (f y) (f x) (put q) ↔
            LiteralSourceRosterLe schema {β} y x q)) := by
  let : Countable (Rank a) := hc
  let : Countable (Rank b) := hi.injective.countable
  let D := printedDiagramSpec S
  let pre : RawPrefix D 0 := fun r=>False.elim (not_lt_zero r.property)
  let base := completeRawPrefix D pre
  have good : goodAnchoring D 0 base :=
    goodAnchoring_of_distinctRawPrefix L hc D base (fun _ hr=>False.elim (not_lt_zero hr))
  have hLower (q : Rank b) : 0≤(put q).1 := zero_le
  have hPath (q : Rank b) (hq : 0<q.1) (hL : IsSuccLimit (put q).1) : q∈({β} : Set (Rank b)) := by
    by_cases e : q=β
    · exact e
    · obtain ⟨j,hj⟩ := hSucc q e hq
      exact False.elim (not_isSuccLimit_succ j (hj.symm ▸ hL))
  let B := printedPlacementAlphabet S hc put hi hLower {β} hPath
  let aug := literalSourceToAugmented schema {β}
  let f := B.place base good ∘ aug
  have hCut (x y) (t : Ordinal.{u}) :
      Prefix D t (f x) (f y) ↔ ∀ q : Rank b,(put q).1<t→
        LiteralSourceRosterLe schema {β} x y q ∧ LiteralSourceRosterLe schema {β} y x q := by
    simpa only [f,Function.comp_apply,aug,←literalSourceRosterLe_interpreted] using
      printed_anchored_placement_literal_cut S hc put hi hLower {β} hPath pre good (aug x) (aug y) t
  refine ⟨f,(B.place_measurable base good).comp (literalSourceToAugmented_measurable schema {β}),
      hCut,fun x y=>?_,?_⟩
  · exact (hCut x y a).trans ⟨fun h q=>h q (put q).2,fun h q _=>h q⟩
  · intro x y q h
    have hh := (literalSourceFirstDifference_interpreted schema {β} x y q).mp h
    have hBefore (r : Rank a) (hr : r.1<(put q).1) (_ : 0≤r.1) :
        B.symbolsLe (aug x) (aug y) r ∧ B.symbolsLe (aug y) (aug x) r :=
      scheduledAlphabet_before_first put hi hh r hr
    obtain ⟨hP,hX,hY⟩ := B.first_difference_transport base good L hc (aug x) (aug y)
      (put q) (hLower q) hBefore
    obtain ⟨hx,hy⟩ := scheduledAlphabet_at_first put hi hh
    have hx' := hX.trans (hx.trans (literalSourceRosterLe_interpreted schema {β} x y q).symm)
    have hy' := hY.trans (hy.trans (literalSourceRosterLe_interpreted schema {β} y x q).symm)
    exact ⟨hP,fun k=>h.2 ⟨hx'.mp k.1,hy'.mp k.2⟩,hx',hy'⟩

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printed_limit_transfer_placement_4_5_9
