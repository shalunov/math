import IU931ColorPiece
import IU931Atoms
import IU931Recode
import IU931Complete

/-! The positive alternative of Miller's indexed dichotomy gives actual
essential countability. We use nonmeager fibers to construct the countable
complete section directly. -/
namespace InvariantsUniversality.ProductsAndOrbit931
open Set MeasureTheory
open HKLColoring (graphOf)

universe u v w

def MillerColorable (G : Type w) [Group G] [MetricSpace G] (X : Type u)
    [MeasurableSpace X] [MulAction G X] : Prop :=
  ∃ (B : ℕ → Set X) (c : ℕ → ℕ → X → ℕ),
    (∀ i, MeasurableSet (B i)) ∧ (∀ x, ∃ i, x ∈ B i) ∧ (∀ i j, Measurable (c i j)) ∧
    ∀ i j, ∀ x ∈ B i, ∀ y ∈ B i, move (delta G i) x y → c i j x = c i j y →
      move (delta G j) x y

theorem coloring_ec {G : Type w} [Group G] [MetricSpace G] [PolishSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {X : Type u} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousSMul G X]
    (li : ∀ g a b : G, dist (g*a) (g*b) = dist a b)
    (ri : ∀ g a b : G, dist (a*g) (b*g) = dist a b)
    (act : Measurable (fun p : G × X => p.1 • p.2))
    (bor : MeasurableSet (graphOf (orbitRel G (X := X))))
    (col : MillerColorable G X) : EC.{u,v} (orbitRel G (X := X)) := by
  let : CompleteSpace G := tsi_complete li ri
  obtain ⟨B,c,mb,cover,mc,small⟩ := col
  let D (n : ℕ) := {x ∈ B (Nat.unpair n).1 |
    c (Nat.unpair n).1 ((Nat.unpair n).1 + 1) x = (Nat.unpair n).2}
  have md (n : ℕ) : MeasurableSet (D n) :=
    (mb _).inter ((measurableSet_singleton _).preimage (mc _ _))
  have hd (x : X) : ∃ n, x ∈ D n := by
    obtain ⟨i,hi⟩ := cover x
    refine ⟨Nat.pair i (c i (i+1) x), ?_⟩
    simpa only [D, Nat.unpair_pair, mem_ofPred_eq, and_true] using hi
  have tight (n : ℕ) (x : X) (hx : x ∈ D n) (y : X) (hy : y ∈ D n)
      (h : move (delta G (Nat.unpair n).1) x y) :
      move (delta G ((Nat.unpair n).1 + 1)) x y :=
    small _ _ x hx.1 y hy.1 h (hx.2.trans hy.2.symm)
  choose p mp ep atom using fun n =>
    piece_limit ri act (Nat.unpair n).1 (D n) (md n) (tight n) (c _) (mc _)
      (fun j x hx y hy => small _ j x hx.1 y hy.1)
  apply recode_ec
  apply atoms_ec act bor p mp ep
  intro x
  have large : ∃ n, ¬IsMeagre {g : G | g • x ∈ D n} := by
    by_contra! hn
    apply not_isMeagre_of_isOpen (isOpen_univ (X := G)) univ_nonempty
    apply (isMeagre_iUnion hn).mono
    exact fun g _ => mem_iUnion.mpr (hd (g • x))
  obtain ⟨n,h⟩ := large
  exact ⟨n,atom n x h⟩

end InvariantsUniversality.ProductsAndOrbit931
