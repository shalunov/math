import IU931IndexedOrbit
import IU931Chains
import IU931HyperDichotomy

/-! The two residual obstructions are now linked on the same action. -/
namespace InvariantsUniversality.ProductsAndOrbit931
open HKLColoring
universe u v w
variable {G : Type w} [Group G] [MetricSpace G] [PolishSpace G]
  [IsTopologicalGroup G] {X : Type u} [TopologicalSpace X] [PolishSpace X]
  [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X]

theorem tree_of_not_ic (bor : MeasurableSet (graphOf (orbitRel G (X := X))))
    (nic : ¬ PropertyIC G X) :
    ∃ k, TreeHom (fun m r => HChain G (X := X) k m r) := by
  by_contra! h
  apply nic
  intro k
  have ana := HChain_analytic (G := G) (X := X)
    (fun _ => move_open_borel bor Metric.isOpen_ball) k
  obtain ⟨A,m,b,c,i⟩ := (hyper_alternative _ ana).resolve_right (h k)
  exact ⟨A,m,b,c,fun j => (hIndependent_iff_no_HChain k (m j) (A j)).mpr (i j)⟩

theorem tree_of_no_eThree_non_ec [MeasurableSpace G] [BorelSpace G]
    (li : ∀ g a b : G, dist (g*a) (g*b) = dist a b)
    (ri : ∀ g a b : G, dist (a*g) (b*g) = dist a b)
    (act : Measurable (fun p : G × X => p.1 • p.2))
    (bor : MeasurableSet (graphOf (orbitRel G (X := X))))
    (no : ¬ ∃ f, MeasureCategory.Reduction eThree (orbitRel G (X := X)) f)
    (ne : ¬ EC.{u,v} (orbitRel G (X := X))) :
    ∃ k, TreeHom (fun m r => HChain G (X := X) k m r) :=
  tree_of_not_ic bor (not_ic_of_no_eThree_non_ec li ri act bor no ne)

end InvariantsUniversality.ProductsAndOrbit931
