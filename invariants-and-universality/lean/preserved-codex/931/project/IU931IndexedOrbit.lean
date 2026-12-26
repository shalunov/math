import IU931MillerIndexed
import IU931TransportGraphs

/-! Miller's dichotomy on the actual transporter differences. -/
namespace InvariantsUniversality.ProductsAndOrbit931
open Set MeasureTheory HKLColoring

universe u v w

variable {G : Type w} [Group G] [MetricSpace G] [PolishSpace G]
  [IsTopologicalGroup G] {X : Type u} [TopologicalSpace X] [PolishSpace X]
  [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X]

theorem orbit_indexed_dichotomy
    (bor : MeasurableSet (graphOf (orbitRel G (X := X)))) :
    MillerColorable G X ∨ IndexedGZero G X := by
  rcases indexed_alternative (jumpGraph G) (jump_analytic bor) jump_mono with col | hom
  · exact Or.inl (jump_color.mp col)
  · exact Or.inr hom

theorem non_ec_indexed [MeasurableSpace G] [BorelSpace G]
    (li : ∀ g a b : G, dist (g*a) (g*b) = dist a b)
    (ri : ∀ g a b : G, dist (a*g) (b*g) = dist a b)
    (act : Measurable (fun p : G × X => p.1 • p.2))
    (bor : MeasurableSet (graphOf (orbitRel G (X := X))))
    (ne : ¬ EC.{u,v} (orbitRel G (X := X))) : IndexedGZero G X :=
  (orbit_indexed_dichotomy bor).resolve_left fun col => ne (coloring_ec li ri act bor col)

theorem not_ic_of_no_eThree_non_ec [MeasurableSpace G] [BorelSpace G]
    (li : ∀ g a b : G, dist (g*a) (g*b) = dist a b)
    (ri : ∀ g a b : G, dist (a*g) (b*g) = dist a b)
    (act : Measurable (fun p : G × X => p.1 • p.2))
    (bor : MeasurableSet (graphOf (orbitRel G (X := X))))
    (no : ¬ ∃ f, MeasureCategory.Reduction eThree (orbitRel G (X := X)) f)
    (ne : ¬ EC.{u,v} (orbitRel G (X := X))) : ¬ PropertyIC G X := by
  intro ic
  obtain ⟨f,_,red⟩ := section_seven bor li ri ic (non_ec_indexed li ri act bor ne)
  exact no ⟨f,red⟩

end InvariantsUniversality.ProductsAndOrbit931
