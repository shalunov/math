import Components
import Forward
import Composition

open SimpleGraph

namespace CofiniteChain

/-- Finite graphs up to a choice of labeling. -/
abbrev FiniteGraph := Σ k : ℕ, SimpleGraph (Fin k)

def obstructions (n : ℕ) : List FiniteGraph :=
  [⟨3, triangle⟩, ⟨4, claw⟩, ⟨n + 2, pathGraph (n + 2)⟩]

def Avoids {V : Type*} (H : SimpleGraph V) (L : List FiniteGraph) : Prop :=
  ∀ F ∈ L, ¬ Minor F.2 H

/-- The minor ideal ranges over all countable graphs, including finite
and empty graphs. The test graph universe can be chosen independently. -/
def IsCofinite.{u,v} {V : Type u} (G : SimpleGraph V) : Prop :=
  Infinite V ∧ Countable V ∧ ∃ L : List FiniteGraph,
    ∀ {W : Type v} [Countable W] (H : SimpleGraph W), Minor H G ↔ Avoids H L

variable {V : Type*} {H : SimpleGraph V} {n : ℕ}

theorem avoids_iff :
    Avoids H (obstructions n) ↔
    ¬ Minor triangle H ∧ ¬ Minor claw H ∧ ¬ Minor (pathGraph (n + 2)) H := by
  simp [Avoids, obstructions]

theorem avoids_of_minor (h : Minor H (U n)) : Avoids H (obstructions n) := by
  refine avoids_iff.mpr ⟨fun t => no_triangle n (t.trans h), fun c => no_claw n (c.trans h), ?_⟩
  intro p
  exact Nat.not_succ_le_self n (path_bound (k := n + 1) (p.trans h))

theorem paths_of_avoids (h : Avoids H (obstructions n)) : BoundedPaths H n := by
  obtain ⟨ht, hc, hp⟩ := avoids_iff.mp h
  exact component_ordering ht hc hp

theorem minor_iff_paths [Countable V] :
    Minor H (U n) ↔ BoundedPaths H n :=
  ⟨fun h => paths_of_avoids (avoids_of_minor h), minor_of_components⟩

theorem minor_iff_avoids [Countable V] :
    Minor H (U n) ↔ Avoids H (obstructions n) :=
  ⟨avoids_of_minor, fun h => minor_of_components (paths_of_avoids h)⟩

theorem cofinite_U.{v} (n : ℕ) : IsCofinite.{0,v} (U n) :=
  ⟨inferInstance, inferInstance, obstructions n, fun _ => minor_iff_avoids⟩

end CofiniteChain
