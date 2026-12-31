import JR.Rotate
import JR.Separator

/-! Jaffe–Raban §1.3, the structural equivalence in inv:augmenting.
The cyclic test allows all finite tuples and all permutations. -/
open Set MeasureTheory
open InvariantsUniversality.HKLColoring
namespace JR

section Polish
variable {X Y : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]

theorem bipartite_indicators {R M : Set (X × Y)} (hR : AnalyticSet R)
    (hG : AnalyticSet (M ∩ R)) (hD : AnalyticSet (M \ R))
    (h : Bipartite R M) : Indicators R M := by
  let : MeasurableSpace (X ⊕ Y) := borel _
  let : BorelSpace (X ⊕ Y) := ⟨rfl⟩
  obtain ⟨W, hm, hw⟩ := separate hR hG hD continuous_inl continuous_inr h
  exact ⟨_, _, hm.preimage continuous_inl.measurable, hm.preimage continuous_inr.measurable, hw⟩

theorem preorder_indicator {R M : Set (X × X)} (hR : AnalyticSet R)
    (hG : AnalyticSet (M ∩ R)) (hD : AnalyticSet (M \ R))
    (h : NoPath R M id id) : Single R M := by
  obtain ⟨W, hm, hw⟩ := separate hR hG hD continuous_id continuous_id h
  exact ⟨W, hm, hw⟩

/-- The bipartite equivalence with no additional regularity of the cost.
We retain the printed analytic M hypothesis although the two analytic pieces suffice. -/
theorem augmenting (R M : Set (X × Y)) (hR : AnalyticSet R) (_hM : AnalyticSet M)
    (hG : AnalyticSet (M ∩ R)) (hD : AnalyticSet (M \ R)) :
    (Cyclic R M ↔ Bipartite R M) ∧
    (Bipartite R M ↔ Indicators R M) ∧ (Cyclic R M ↔ Indicators R M) := by
  have sep := bipartite_indicators hR hG hD
  exact ⟨⟨cyclic_bipartite, fun h => indicators_cyclic (sep h)⟩,
    ⟨sep, fun h => cyclic_bipartite (indicators_cyclic h)⟩,
    ⟨fun h => sep (cyclic_bipartite h), indicators_cyclic⟩⟩

/-- On a preorder both coordinates use the very same Borel set. -/
theorem augmenting_preorder (R M : Set (X × X)) (hr : ∀ x, (x,x) ∈ R)
    (ht : ∀ ⦃u v w⦄, (u,v) ∈ R → (v,w) ∈ R → (u,w) ∈ R)
    (hR : AnalyticSet R) (_hM : AnalyticSet M) (hG : AnalyticSet (M ∩ R))
    (hD : AnalyticSet (M \ R)) :
    (Cyclic R M ↔ NoPath R M id id) ∧
    (NoPath R M id id ↔ Single R M) ∧ (Cyclic R M ↔ Single R M) := by
  have sep := preorder_indicator hR hG hD
  have nec := cyclic_preorder (N := M) hr ht
  exact ⟨⟨nec, fun h => single_cyclic (sep h)⟩,
    ⟨sep, fun h => nec (single_cyclic h)⟩, ⟨fun h => sep (nec h), single_cyclic⟩⟩

theorem augmenting_borel (R M : Set (X × Y)) (hR : MeasurableSet R) (hM : AnalyticSet M) :
    (Cyclic R M ↔ Bipartite R M) ∧
    (Bipartite R M ↔ Indicators R M) ∧ (Cyclic R M ↔ Indicators R M) :=
  augmenting R M hR.analyticSet hM (analytic_inter hM hR.analyticSet)
    (analytic_inter hM hR.compl.analyticSet)

theorem augmenting_preorder_borel (R M : Set (X × X)) (hr : ∀ x, (x,x) ∈ R)
    (ht : ∀ ⦃u v w⦄, (u,v) ∈ R → (v,w) ∈ R → (u,w) ∈ R)
    (hR : MeasurableSet R) (hM : AnalyticSet M) :
    (Cyclic R M ↔ NoPath R M id id) ∧
    (NoPath R M id id ↔ Single R M) ∧ (Cyclic R M ↔ Single R M) :=
  augmenting_preorder R M hr ht hR.analyticSet hM (analytic_inter hM hR.analyticSet)
    (analytic_inter hM hR.compl.analyticSet)

end Polish

section Standard
variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y]

/-- Use the compatible Polish topologies supplied by the standard Borel structures. -/
def SBAnalytic (S : Set (X × Y)) : Prop :=
  let := upgradeStandardBorel X
  let := upgradeStandardBorel Y
  AnalyticSet S

theorem standard_augmenting (R M : Set (X × Y)) (hR : SBAnalytic R) (hM : SBAnalytic M)
    (hG : SBAnalytic (M ∩ R)) (hD : SBAnalytic (M \ R)) :
    (Cyclic R M ↔ Bipartite R M) ∧
    (Bipartite R M ↔ Indicators R M) ∧ (Cyclic R M ↔ Indicators R M) := by
  let := upgradeStandardBorel X
  let := upgradeStandardBorel Y
  exact augmenting R M hR hM hG hD

theorem standard_preorder (R M : Set (X × X)) (hr : ∀ x, (x,x) ∈ R)
    (ht : ∀ ⦃u v w⦄, (u,v) ∈ R → (v,w) ∈ R → (u,w) ∈ R)
    (hR : SBAnalytic R) (hM : SBAnalytic M) (hG : SBAnalytic (M ∩ R))
    (hD : SBAnalytic (M \ R)) :
    (Cyclic R M ↔ NoPath R M id id) ∧
    (NoPath R M id id ↔ Single R M) ∧ (Cyclic R M ↔ Single R M) := by
  let := upgradeStandardBorel X
  exact augmenting_preorder R M hr ht hR hM hG hD

end Standard
end JR
