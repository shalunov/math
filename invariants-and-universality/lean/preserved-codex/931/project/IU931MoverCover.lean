import IU931PairMeagre
import IU931Prefix

/-! Countable Baire covers for the group elements realizing a prescribed
overwrite of a finite prefix. -/

namespace InvariantsUniversality.ProductsAndOrbit931
open TopologicalSpace
open JPCube (Cantor)

universe u w

theorem mover_cover {G : Type w} [Group G] [MetricSpace G] [PolishSpace G]
    {X : Type u} [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
    {φ : Cantor → X} (cont : Continuous φ)
    (h : ∀ (a : ℕ) (x y : Cantor), (∀ j ≥ a, x j = y j) → orbitRel G (φ x) (φ y))
    (a : ℕ) (b : Fin a → Bool) (r : ℕ) :
    ∃ C : ℕ → Set Cantor, (∀ m, BaireMeasurableSet (C m)) ∧ (∀ x, ∃ m, x ∈ C m) ∧
      ∀ m, ∀ x ∈ C m, ∀ y ∈ C m, ∃ g g' : G,
        g • φ x = φ (overwrite a b x) ∧ g' • φ y = φ (overwrite a b y) ∧
        dist g g' < (1 / 2 : ℝ) ^ r := by
  let : PolishSpace Bool := inferInstance
  let : PolishSpace Cantor := PolishSpace.mk
  let ε := (1 / 2 : ℝ) ^ r
  let W (m : ℕ) := Metric.ball (denseSeq G m) (ε / 2)
  let C (m : ℕ) := {x | move (W m) (φ x) (φ (overwrite a b x))}
  refine ⟨C, fun m => move_baire cont (cont.comp (continuous_overwrite a b))
    (show IsOpen (W m) from Metric.isOpen_ball), ?_, ?_⟩
  · intro x
    obtain ⟨g, hg⟩ := h a x (overwrite a b x) fun j hj => by
      simp only [overwrite, dite_eq_right (not_lt.mpr hj)]
    have hε : 0 < ε := pow_pos (by norm_num) _
    obtain ⟨m, hm⟩ := (denseRange_denseSeq G).exists_mem_open Metric.isOpen_ball
      ⟨g, Metric.mem_ball_self (half_pos hε)⟩
    exact ⟨m, g, Metric.mem_ball.mpr ((dist_comm g _).trans_lt (Metric.mem_ball.mp hm)), hg⟩
  · rintro m x ⟨g, hg, ex⟩ y ⟨g', hg', ey⟩
    exact ⟨g, g', ex, ey, (dist_triangle_right g g' (denseSeq G m)).trans_lt
      ((add_lt_add (Metric.mem_ball.mp hg) (Metric.mem_ball.mp hg')).trans_eq (add_halves ε))⟩

end InvariantsUniversality.ProductsAndOrbit931
