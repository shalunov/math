import IUChange
import IUEdgeSequence
import IUCubeEdges

/-!
Invariants and Universality, Theorem A.5.2.
The statements use probabilities defined on the connected pairs,
real radii, graph cubes and the sets of classes hit by closed balls.
The action conclusion contains an increasing sequence of equivalence
relations with finite classes at every vertex.
-/
noncomputable section
open scoped Classical
open SimpleGraph GH Finset MedianCore
namespace IUMedian
universe u
variable {X : Type u} {G : SimpleGraph X}
open Weiss MeasureTheory
open scoped ENat
variable [MeasurableSpace X]
variable [StandardBorelSpace X]

variable {D : ℕ}

/-- Uniform amenability of median graphings. Read the first two
conjuncts as (i) iff (ii), and (ii) iff (iii), respectively. -/
theorem appendix_A_5_2 (adj : MeasurableSet {p : X × X | G.Adj p.1 p.2})
    (bd : DegreeBound G) (M : Median G) (cub : GraphCubeBound G D) :
    (ComponentAmenable G ↔ realAsdimB G < ⊤) ∧
    (realAsdimB G < ⊤ ↔ realAsdimB G = realAsdim G ∧ realAsdim G ≤ (D : ℕ∞)) ∧
    (ComponentAmenable G → ComponentUniform G ∧ RealBAsdimLE G D ∧ Everywhere G.Reachable) ∧
    (ComponentAmenable G ↔ EdgeSequence G) := by
  let B := bd.bg adj
  obtain ⟨eq,sharp,more⟩ := finite_dimensional_median_graphings adj bd M cub.metric
  rw [components_iff B,real_borel_eq B,real_asdim_eq B]
  refine ⟨eq,sharp,?_,sequence_iff.symm⟩
  intro h
  obtain ⟨p,q,t⟩ := more h
  exact ⟨p.components,(real_borel_iff B).mpr q,everywhere_iff.mpr t⟩

/-- At a given positive real radius one may ask directly for an actual
Borel partition, including the list of all distinct classes hit at each
center. This also exposes both finite classes and a uniform diameter. -/
theorem sharp_borel_partition (adj : BorelRel G.Adj)
    (bd : DegreeBound G) (M : Median G) (cub : GraphCubeBound G D)
    (a : ComponentAmenable G) (r : ℝ) (hr : 0 < r) :
    ∃ (T : ℝ) (E : X → X → Prop), 0 ≤ T ∧ FiniteBorel E ∧
      (∀ x y, E x y → G.Reachable x y ∧ (G.dist x y : ℝ) ≤ T) ∧
      ∀ x, ∃ L : Finset (Set X),
        (∀ C, C ∈ L ↔ ∃ y, Closed G r x y ∧ {z | E y z} = C) ∧ L.card ≤ D+1 := by
  obtain ⟨T,E,t,e,p⟩ := ((appendix_A_5_2 adj bd M cub).2.2.1 a).2.1 r hr
  let B := bd.bg adj
  refine ⟨T,E,t,⟨p.eqv,e,?_⟩,fun x y h => ⟨p.inside x y h,p.diam x y h⟩,p.classes⟩
  intro x
  exact (B.finite_ball ⌈T⌉₊ x).subset (fun y h =>
    closed_ceil (r:=T) ⟨p.inside x y h,p.diam x y h⟩)

variable {Γ : Type*} [Group Γ] [Countable Γ]

/-- Borel-label criterion. The list need not already be symmetrized,
since its used labels have inverses by the reversal hypothesis. -/
theorem label_criterion (a : Amenable Γ) (adj : BorelRel G.Adj)
    (lab : Labeled G Γ) : DegreeBound G ∧ ComponentAmenable G := by
  obtain ⟨b,u⟩ := finite_labels a adj lab
  exact ⟨b,(components_iff (b.bg adj)).mpr u⟩

/-- The same conclusion for the union relation with Borel labels and
without an ambient measurable action. -/
theorem label_corollary (a : Amenable Γ) (Gs : ℕ → SimpleGraph X)
    (adj : ∀ n, BorelRel (Gs n).Adj) (med : ∀ n, Median (Gs n))
    (dim : ∀ n, ∃ D, GraphCubeBound (Gs n) D) (lab : ∀ n, Labeled (Gs n) Γ)
    (inc : ∀ n, Gs n ≤ Gs (n+1)) :
    Everywhere (fun x y => ∃ n, (Gs n).Reachable x y) := by
  apply everywhere_iff.mpr
  exact labeled_exhaustion a Gs adj med
    (fun n => (dim n).imp fun _ h => h.metric) lab inc (fun _ _ => Iff.rfl)

variable [MulAction Γ X]

/-- Action corollary. The finite lists and the dimension bounds are
chosen after the stage. No freeness, invariant metric or Borel end. -/
theorem action_corollary (am : Amenable Γ) (act : ∀ g : Γ, Measurable (fun x : X => g • x))
    (Gs : ℕ → SimpleGraph X) (adj : ∀ n, MeasurableSet {p : X × X | (Gs n).Adj p.1 p.2})
    (med : ∀ n, Median (Gs n)) (dim : ∀ n, ∃ D, GraphCubeBound (Gs n) D)
    (fin : ∀ n, ∃ S : Finset Γ, ∀ x y, (Gs n).Adj x y → ∃ g ∈ S, g • x = y)
    (inc : ∀ n, Gs n ≤ Gs (n+1))
    (ex : ∀ x y, (∃ n, (Gs n).Reachable x y) ↔ ∃ g : Γ, g • x = y) :
    Everywhere (fun x y : X => ∃ g : Γ, g • x = y) :=
  everywhere_iff.mpr (action_exhaustion am act Gs adj med
    (fun n => (dim n).imp fun _ h => h.metric) fin inc ex)

/-- A direct entry point with Mathlib's orbit relation. The dimension
assumption follows here from the finite lists by counting the neighbors
of the origin of each cube. -/
theorem action_orbitRel (am : Amenable Γ) (act : BorelAction Γ X)
    (Gs : ℕ → SimpleGraph X) (adj : ∀ n, BorelRel (Gs n).Adj)
    (med : ∀ n, Median (Gs n)) (fin : ∀ n, Translates Γ (Gs n))
    (inc : ∀ n, Gs n ≤ Gs (n+1))
    (ex : ∀ x y, (∃ n, (Gs n).Reachable x y) ↔ (MulAction.orbitRel Γ X).r x y) :
    Hyperfinite (MulAction.orbitRel Γ X).r := by
  rw [← orbit_eq Γ X] at ex ⊢
  exact everywhere_iff.mp (action_corollary am act Gs adj med
    (fun n => cube_of_degree (finite_translates act am (adj n) (fin n)).1) fin inc ex)

end IUMedian

namespace IUMedian
universe u v
open Weiss
open scoped ENat

/-- One theorem to export the numbered statement together with both
applications. The graph, label and action clauses are independently
quantified. A label or an action is never a premise of the first clause. -/
theorem appendix_A_5_2_complete (X : Type u) [MeasurableSpace X] [StandardBorelSpace X] :
    (∀ (G : SimpleGraph X) (D : ℕ), BorelRel G.Adj → DegreeBound G → Median G →
      GraphCubeBound G D →
        (ComponentAmenable G ↔ realAsdimB G < ⊤) ∧
        (realAsdimB G < ⊤ ↔ realAsdimB G = realAsdim G ∧ realAsdim G ≤ (D : ℕ∞)) ∧
        (ComponentAmenable G → ComponentUniform G ∧ RealBAsdimLE G D ∧
          Weiss.Hyperfinite G.Reachable)) ∧
    (∀ (Γ : Type v) [Group Γ] [Countable Γ] (G : SimpleGraph X), Amenable Γ →
      BorelRel G.Adj → Labeled G Γ → DegreeBound G ∧ ComponentAmenable G) ∧
    (∀ (Γ : Type v) [Group Γ] [Countable Γ] [MulAction Γ X], Amenable Γ →
      BorelAction Γ X → ∀ Gs : ℕ → SimpleGraph X,
      (∀ n, BorelRel (Gs n).Adj) → (∀ n, Median (Gs n)) →
      (∀ n, ∃ D, GraphCubeBound (Gs n) D) → (∀ n, Translates Γ (Gs n)) →
      (∀ n, Gs n ≤ Gs (n+1)) →
      (∀ x y, (∃ n, (Gs n).Reachable x y) ↔ Orbit Γ x y) →
      Weiss.Hyperfinite (Orbit Γ : X → X → Prop)) := by
  refine ⟨?_,?_,?_⟩
  · intro G D a b m d
    obtain ⟨s,t,u,_⟩ := appendix_A_5_2 a b m d
    exact ⟨s,t,fun h => ⟨(u h).1,(u h).2.1,everywhere_iff.mp (u h).2.2⟩⟩
  · intro Γ _ _ G
    exact label_criterion
  · intro Γ _ _ _ am act Gs adj m d f inc ex
    exact everywhere_iff.mp (action_corollary am act Gs adj m d f inc ex)

end IUMedian
