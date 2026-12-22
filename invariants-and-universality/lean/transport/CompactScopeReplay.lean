module

public import ObservablePrice
import Mathlib.MeasureTheory.Measure.Continuity

public section
open scoped ENNReal BigOperators Classical
open Set MeasureTheory

namespace InvariantsUniversality.Transport.FiniteObservable

/-- At a fixed finite measure, shrinking positively cofinal closed thickenings
recover exactly the closed set's mass. This is not a moving-measure statement. -/
theorem measure_closed_eq_iInf_cthickenings {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {K : Set X} (hK : IsClosed K) (r : ℕ → ℝ) (hr : Antitone r)
    (hsmall : ∀ ε > 0, ∃ n, 0 < r n ∧ r n ≤ ε) :
    μ K = ⨅ n, μ (Metric.cthickening (r n) K) := by
  have h0 (ε : ℝ) (hε : 0 < ε) : ((Set.range r) ∩ Ioc 0 ε).Nonempty := by
    obtain ⟨n, hn, hn'⟩ := hsmall ε hε
    exact ⟨r n, mem_range_self n, hn, hn'⟩
  have hEq : K = ⋂ n, Metric.cthickening (r n) K := by
    have h := Metric.closure_eq_iInter_cthickening' K (Set.range r) h0
    rw [hK.closure_eq, Set.biInter_range] at h
    exact h
  have hant : Antitone (fun n => Metric.cthickening (r n) K) :=
    fun i j hij => Metric.cthickening_mono (hr hij) K
  calc
    μ K = μ (⋂ n, Metric.cthickening (r n) K) := congrArg μ hEq
    _ = _ := hant.measure_iInter
      (fun _ => Metric.isClosed_cthickening.measurableSet.nullMeasurableSet)
      ⟨0, measure_ne_top μ _⟩

/-- Even the closed equality relation on an infinite space cannot factor through
a finite row observation. Thus the exact finite-observation theorem is not an
exact price theorem for all compact upper levels. -/
theorem equality_not_finite_observable {X I J : Type*} [Infinite X] [Finite I]
    (a : X → I) (b : X → J) (E : I → J → Prop) :
    ¬ (∀ x y, x = y ↔ E (a x) (b y)) := by
  intro h
  have hinj : Function.Injective a := by
    intro x y hxy
    have hy := (h y y).mp rfl
    exact (h x y).mpr (hxy.symm ▸ hy)
  have : Finite X := Finite.of_injective a hinj
  exact _root_.not_finite X

#print axioms finiteLift_real_subplan
#print axioms finiteProjection_real
#print axioms exists_borel_quantizer
#print axioms cellEnvelope_subset_thickening
#print axioms compact_grid_price_bracket
#print axioms observable_price_weak_dual
#print axioms measurable_price_of_finite_observations
#print axioms measure_closed_eq_iInf_cthickenings
#print axioms equality_not_finite_observable

end InvariantsUniversality.Transport.FiniteObservable
