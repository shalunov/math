import IU931Gao
import IU931Prune
import IU931MillerColor

/-! The indexed family for the transporter relations. A jump at (i,j)
admits a move in Δᵢ and admits none in Δⱼ. -/

namespace InvariantsUniversality.ProductsAndOrbit931
open MeasureTheory

universe u w

def jumpGraph (G : Type w) [Group G] [MetricSpace G] {X : Type u} [MulAction G X]
    (i j : ℕ) : Set (X × X) :=
  {p | move (delta G i) p.1 p.2 ∧ ¬ move (delta G j) p.1 p.2}

variable {G : Type w} [Group G] [MetricSpace G] {X : Type u} [MulAction G X]

theorem jump_analytic [PolishSpace G] [IsTopologicalGroup G] [TopologicalSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [ContinuousSMul G X]
    (bor : MeasurableSet (HKLColoring.graphOf (orbitRel G (X := X)))) (i j : ℕ) :
    AnalyticSet (jumpGraph G (X := X) i j) := by
  have mb (n : ℕ) := move_open_borel bor (show IsOpen (delta G n) from Metric.isOpen_ball)
  exact ((mb i).inter (mb j).compl).analyticSet

theorem jump_symm (ri : ∀ g a b : G, dist (a * g) (b * g) = dist a b)
    (i j : ℕ) (x y : X) :
    (x,y) ∈ jumpGraph G i j → (y,x) ∈ jumpGraph G i j :=
  fun h => ⟨delta_reverse ri h.1, fun rev => h.2 (delta_reverse ri rev)⟩

theorem jump_nonloop (i j : ℕ) (x : X) : (x,x) ∉ jumpGraph G i j :=
  fun h => h.2 ⟨1, Metric.mem_ball_self (pow_pos (by norm_num) _), one_smul G x⟩

theorem jump_mono (i : ℕ) : Monotone (jumpGraph G (X := X) i) := by
  intro m n le p hp
  refine ⟨hp.1, ?_⟩
  rintro ⟨g, hg, eg⟩
  exact hp.2 ⟨g, delta_mono le hg, eg⟩

theorem jump_color [MeasurableSpace X] :
    IndexColor (jumpGraph G (X := X)) ↔ MillerColorable G X := by
  constructor
  · rintro ⟨B, c, mb, cover, mc, color⟩
    refine ⟨B, c, mb, cover, mc, ?_⟩
    intro i j x hx y hy step eq
    by_contra no
    exact color i j x hx y hy ⟨step, no⟩ eq
  · rintro ⟨B, c, mb, cover, mc, small⟩
    refine ⟨B, c, mb, cover, mc, ?_⟩
    intro i j x hx y hy edge eq
    exact edge.2 (small i j x hx y hy edge.1 eq)

end InvariantsUniversality.ProductsAndOrbit931
