import IU931Refinements
import IU931Reflection
import IU931Complete
import IU931Realization

/-! The compatible action model and the construction after the two
dichotomy inputs in Grebík §7, on the original carrier. -/
namespace InvariantsUniversality.ProductsAndOrbit931
open Set MeasureTheory MeasureCategory
open HKLColoring (graphOf)

universe u w

variable {G : Type w} [Group G] {X : Type u} [MeasurableSpace X] [MulAction G X]

theorem action_model [t : TopologicalSpace G] [PolishSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [StandardBorelSpace X]
    (tsi : AdmitsTSI G) (act : Measurable (fun p : G × X => p.1 • p.2)) :
    ∃ (m : MetricSpace G) (τ : TopologicalSpace X),
      m.toUniformSpace.toTopologicalSpace = t ∧ @CompleteSpace G m.toUniformSpace ∧
      (∀ g a b : G, m.dist (g*a) (g*b) = m.dist a b) ∧
      (∀ g a b : G, m.dist (a*g) (b*g) = m.dist a b) ∧
      @PolishSpace X τ ∧ @BorelSpace X τ ‹MeasurableSpace X› ∧ @ContinuousSMul G X _ t τ := by
  obtain ⟨m,eq,c,li,ri⟩ := tsi.complete_metric
  obtain ⟨τ,hτ,hb,ca,_⟩ := vaught_realization act ∅ countable_empty
    (fun _ h => False.elim (notMem_empty _ h))
  exact ⟨m,τ,eq,c,li,ri,hτ,hb,ca⟩

theorem section_seven [MetricSpace G] [PolishSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [T2Space X] [BorelSpace X] [ContinuousSMul G X]
    (bor : MeasurableSet (graphOf (orbitRel G (X := X))))
    (li : ∀ g a b : G, dist (g*a) (g*b) = dist a b)
    (ri : ∀ g a b : G, dist (a*g) (b*g) = dist a b)
    (ic : PropertyIC G X) (start : IndexedGZero G X) :
    ∃ f, Continuous f ∧ Reduction eThree (orbitRel G (X := X)) f := by
  let : CompleteSpace G := tsi_complete li ri
  obtain ⟨k,l,ψ,hk,_,cont,edges,hind⟩ := refine_indexed li ri ic start
  refine grebik_reduction bor ri hk cont edges (fun _ => Metric.ball_mem_nhds _ (by positivity)) ?_
  intro i
  obtain ⟨m,le,ind⟩ := hind i
  exact ⟨m,delta_mono le,ind⟩

end InvariantsUniversality.ProductsAndOrbit931
