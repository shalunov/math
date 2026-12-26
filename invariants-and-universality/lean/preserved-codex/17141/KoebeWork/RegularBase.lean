import IU17141.Common
import Mathlib.Combinatorics.SimpleGraph.Dart
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Complex.Basic

/-! Topological drawings by simple continuous arcs in the plane. -/

namespace PlanarHost
open SimpleGraph unitInterval
universe u

/-- An oriented parametrization for each dart. Applying the disjointness
condition with the two darts interchanged forces the second parameter to
be an endpoint too. Injectivity of the vertex map then makes the endpoint
a common vertex. -/
structure Drawing {V : Type u} (G : SimpleGraph V) where
  p : V → ℂ
  inj : Function.Injective p
  γ : G.Dart → I → ℂ
  cont : ∀ d, Continuous (γ d)
  simple : ∀ d, Function.Injective (γ d)
  start : ∀ d, γ d 0 = p d.fst
  finish : ∀ d, γ d 1 = p d.snd
  rev : ∀ d t, γ d.symm t = γ d (σ t)
  avoid : ∀ d v t, γ d t = p v → t = 0 ∨ t = 1
  apart : ∀ d e s t, d.edge ≠ e.edge → γ d s = γ e t → s = 0 ∨ s = 1

/-- A drawing with radial spokes inside common-radius vertex balls. -/
structure Regular {V : Type u} (G : SimpleGraph V) extends Drawing G where
  r : ℝ
  pos : 0 < r
  ρ : I
  lt : ρ < σ ρ
  gt : 0 < ρ
  ray : ∀ d (t : I), t ≤ ρ →
    γ d t = p d.fst + ((t.val / ρ.val : ℝ) : ℂ) * (γ d ρ - p d.fst)
  radius : ∀ d, dist (γ d ρ) (p d.fst) = r
  outside : ∀ d t v, ρ ≤ t → σ ρ ≥ t → r ≤ dist (γ d t) (p v)
  apartV : ∀ i j, i ≠ j → 2*r < dist (p i) (p j)

/-- Closed central subarcs, parametrized again on the unit interval.
Different edges have disjoint images including the new endpoints. -/
structure Trimmed {V : Type u} {G : SimpleGraph V} (D : Drawing G) where
  r : ℝ
  pos : 0 < r
  apart : ∀ i j, i ≠ j → 2*r < dist (D.p i) (D.p j)
  γ : G.Dart → I → ℂ
  cont : ∀ d, Continuous (γ d)
  simple : ∀ d, Function.Injective (γ d)
  rev : ∀ d t, γ d.symm t = γ d (σ t)
  start : ∀ d, dist (γ d 0) (D.p d.fst) = r
  finish : ∀ d, dist (γ d 1) (D.p d.snd) = r
  outside : ∀ d t v, r ≤ dist (γ d t) (D.p v)
  strict : ∀ d t v, t ≠ 0 → t ≠ 1 → r < dist (γ d t) (D.p v)
  disjoint : ∀ d e s t, d.edge ≠ e.edge → γ d s ≠ γ e t

end PlanarHost
