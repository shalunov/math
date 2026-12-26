import IU931MillerFusion
import IU931Infinite

/-! Grebík §7. Miller's fusion preserves E₃ and avoids the pullback orbit
relation on every inequivalent pair. -/
namespace InvariantsUniversality.ProductsAndOrbit931
open Set CubeTrace
open JPCube (Cantor)
open scoped Topology

universe u w

theorem grebik_reduction {G : Type w} [Group G] [MetricSpace G] [PolishSpace G]
    [IsTopologicalGroup G] [CompleteSpace G] {X : Type u} [TopologicalSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X]
    {k : ℕ → ℕ} {V : ℕ → Set G} {φ : Cantor → X}
    (bor : MeasurableSet (HKLColoring.graphOf (orbitRel G (X := X))))
    (ri : ∀ g a b : G, dist (a * g) (b * g) = dist a b)
    (hk : ∀ i, {n | k n = i}.Infinite) (cont : Continuous φ) (edge : refinedEdges k V φ)
    (hV : ∀ j, V j ∈ 𝓝 (1 : G))
    (ind : ∀ i, ∃ m, V i ⊆ delta G m ∧
      ∀ x : Cantor, HIndependent G i m (φ '' initialCylinder k i x)) :
    ∃ f, Continuous f ∧ MeasureCategory.Reduction eThree (orbitRel G (X := X)) f := by
  obtain ⟨c, hom⟩ := grebik_forward ri hk cont edge ind
  let R := {p : Grid × Grid | orbitRel G (φ (readRows k p.1)) (φ (readRows k p.2))}
  obtain ⟨P, cp, preserve, avoid⟩ := miller_avoid k hk R
    (fun i F _ => grebik_pair_meagre hk cont edge hV i F)
  refine ⟨(φ ∘ readRows k) ∘ P, c.comp cp, eThree_borel, bor, (c.comp cp).measurable, ?_⟩
  intro x y
  exact ⟨fun h => hom (P x) (P y) (preserve x y h),
    fun h => by_contra fun ne => avoid x y ne h⟩

end InvariantsUniversality.ProductsAndOrbit931
