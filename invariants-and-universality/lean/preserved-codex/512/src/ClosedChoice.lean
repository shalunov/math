import AnalyticQuotaStandard
import Mathlib.Topology.Maps.Proper.Basic

/-! Borel choice of complete extensions, for the construction in Marker,
Lemma 2.5. We use the published compact selector with equality on the base. -/

namespace IU.Ch5.Marker

open Set TopologicalSpace MeasureTheory
open InvariantsUniversality.HKLColoring InvariantsUniversality.Transport.AnalyticQuota

/-- A Borel choice on all nonempty sections, with arbitrary values outside
the closed projection. Compactness is needed only on the target. -/
theorem closedChoice {X Y : Type} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [PolishSpace Y]
    [CompactSpace Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]
    (R : Set (X × Y)) (hR : IsClosed R) :
    ∃ f : X → Y, Measurable f ∧ ∀ x, (∃ y, (x,y) ∈ R) → (x,f x) ∈ R := by
  classical
  let := upgradeIsCompletelyMetrizable Y
  let E : Setoid X := ⟨Eq, ⟨Eq.refl, Eq.symm, Eq.trans⟩⟩
  have hE : AnalyticSet (graphOf E) :=
    (isClosed_eq (continuous_fst (Y := X)) continuous_snd).analyticSet
  let dom := Prod.fst '' R
  have hd : IsClosed dom := isClosedMap_fst_of_compactSpace _ hR
  let F (x : X) := {y : Y | x ∈ dom → (x,y) ∈ R}
  have closed (x : X) : IsClosed (F x) := by
    by_cases h : x ∈ dom
    · simpa [F, h, Set.preimage] using hR.preimage (continuous_const.prodMk continuous_id
        (f := fun _ : Y => x))
    · simp [F, h]
  have ne (x : X) : (F x).Nonempty := by
    by_cases h : x ∈ dom
    · obtain ⟨⟨_,y⟩, hy, rfl⟩ := h
      exact ⟨y, fun _ => hy⟩
    exact ⟨Classical.arbitrary Y, fun hx => (h hx).elim⟩
  have miss (C : Set Y) (hC : IsClosed C) : AnalyticSet {x | ¬ (F x ∩ C).Nonempty} := by
    by_cases hc : C.Nonempty
    · let hit := Prod.fst '' (R ∩ (Prod.snd ⁻¹' C))
      have hh : IsClosed hit := isClosedMap_fst_of_compactSpace _ (hR.inter (hC.preimage continuous_snd))
      have eq : {x | ¬ (F x ∩ C).Nonempty} = dom \ hit := by
        ext x
        constructor
        · intro hx
          refine ⟨by_contra fun h => hx ⟨hc.choose, fun h' => (h h').elim, hc.choose_spec⟩, ?_⟩
          rintro ⟨⟨_,y⟩, ⟨hr, hy⟩, rfl⟩
          exact hx ⟨y, fun _ => hr, hy⟩
        · rintro ⟨hx, hm⟩ ⟨y, hy, hyC⟩
          exact hm ⟨(x,y), ⟨hy hx, hyC⟩, rfl⟩
      rw [eq]
      exact (hd.measurableSet.diff hh.measurableSet).analyticSet
    · rw [Set.not_nonempty_iff_eq_empty.mp hc]
      simpa using (isClosed_univ : IsClosed (univ : Set X)).analyticSet
  obtain ⟨f, hf, _, sel⟩ := invariant_borel_compact_selector E hE F closed ne
    (fun _ _ h => congrArg F h) miss
  exact ⟨f, hf, fun x ⟨y, hy⟩ => sel x ⟨(x,y), hy, rfl⟩⟩

end IU.Ch5.Marker

#print axioms IU.Ch5.Marker.closedChoice
