import IU931Colors
import IU931ColorLimit
import IU931LocalPiece

/-! A single piece of Miller's coloring alternative. The limit map has a
nonmeager fiber on every orbit hitting the piece nonmeagerly. -/
namespace InvariantsUniversality.ProductsAndOrbit931
open Set MeasureTheory BorelCategory

universe u w

variable {G : Type w} [Group G] [MetricSpace G] [PolishSpace G] [IsTopologicalGroup G]
    [CompleteSpace G] [MeasurableSpace G] [BorelSpace G]
    {X : Type u} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousSMul G X]

theorem piece_limit (ri : ∀ g a b : G, dist (a*g) (b*g) = dist a b)
    (act : Measurable (fun p : G × X => p.1 • p.2))
    (i : ℕ) (B : Set X) (mb : MeasurableSet B)
    (tight : ∀ x ∈ B, ∀ y ∈ B, move (delta G i) x y → move (delta G (i+1)) x y)
    (c : ℕ → X → ℕ) (mc : ∀ n, Measurable (c n))
    (small : ∀ n, ∀ x ∈ B, ∀ y ∈ B, move (delta G i) x y → c n x = c n y →
        move (delta G n) x y) :
    ∃ p : X → X, Measurable p ∧ (∀ x, orbitRel G x (p x)) ∧
      ∀ x, (¬ IsMeagre {g : G | g • x ∈ B}) → ∃ y, ¬ IsMeagre {g : G | p (g • x) = y} := by
  let A := {x ∈ B | ¬ IsMeagre {g ∈ delta G i | g • x ∈ B}}
  have ma : MeasurableSet A := by
    apply mb.inter
    have hm : MeasurableSet {p : X × G | p.2 • p.1 ∈ B} :=
      mb.preimage (act.comp measurable_swap)
    have h := measurableSet_largeParameters hm (show IsOpen (delta G i) from Metric.isOpen_ball)
    change MeasurableSet {x : X | ¬ IsMeagre {g ∈ delta G i | g • x ∈ B}}
    convert h using 1
    ext x
    change (¬ IsMeagre {g ∈ delta G i | g • x ∈ B}) ↔
      ¬ IsMeagre ({g : G | g • x ∈ B} ∩ delta G i)
    rw [inter_comm]
    exact Iff.rfl
  obtain ⟨z,mz,ez,co⟩ := color_sequence act (delta G i) Metric.isOpen_ball.measurableSet B mb c mc
  have inB (x : X) (hx : x ∈ A) (n : ℕ) := (co x hx.2 x (fun _ _ _ => Iff.rfl) n).1
  have near (x : X) (hx : x ∈ A) (y : X) (hy : y ∈ A) (hxy : move (delta G i) x y)
      (n m : ℕ) : move (delta G i) (z n x) (z m y) := by
    have xz := tight x hx.1 _ (inB x hx n).1 (inB x hx n).2
    have yz := tight y hy.1 _ (inB y hy m).1 (inB y hy m).2
    have xy := tight x hx.1 y hy.1 hxy
    exact close_pair ri xz (tight x hx.1 _ (inB y hy m).1
      (close_pair ri (delta_reverse ri xy) yz))
  have steps (x : X) (hx : x ∈ A) (n : ℕ) : move (delta G n) (z n x) (z (n+1) x) :=
    small n _ (inB x hx n).1 _ (inB x hx _).1
      (near x hx x hx ⟨1, Metric.mem_ball_self (by positivity), one_smul _ _⟩ n (n+1))
      ((co x hx.2 x (fun _ _ _ => Iff.rfl) n).2 _ (Nat.le_succ n))
  obtain ⟨p,mp,ep,lim⟩ := measurable_ray_limit ri mz ez ma steps
  refine ⟨p,mp,ep,?_⟩
  intro x hm
  obtain ⟨D,large,hits,pair,tests⟩ := local_piece ri i B tight x hm
  obtain ⟨h,hh⟩ := nonempty_of_not_isMeagre large
  refine ⟨p (h • x), fun bad => large (bad.mono ?_)⟩
  intro g hg
  apply same_ray_limit (lim _ (hits g hg)) (lim _ (hits h hh)) (G := G)
  intro n
  exact small n _ (inB _ (hits g hg) n).1 _ (inB _ (hits h hh) n).1
    (near _ (hits g hg) _ (hits h hh) (pair g hg h hh) n n)
    ((co _ (hits g hg).2 _ (fun _ hA _ => tests g hg h hh _ hA) n).2 n le_rfl)

end InvariantsUniversality.ProductsAndOrbit931
