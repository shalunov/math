import IU17141.Faces
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.SetTheory.Cardinal.Finite

/-! Combinatorial plane maps. A connected, closed orientable map can be
encoded by oriented face walks using each directed edge once. The dual
must be connected. Euler characteristic two rules out both handles and
pinched vertices (splitting a pinched vertex increases χ). Planarity of
an arbitrary graph is expressed by the finite subgraph criterion. -/

namespace PlanarHost
universe u
open SimpleGraph

variable {V : Type u} {G : SimpleGraph V}

/-- An unoriented edge predicate constant along each facial walk is constant
everywhere. This is connectivity of the dual, expressed without a quotient. -/
def DualConnected (F : FaceSystem G) : Prop :=
  ∀ P : G.Dart → Prop, (∀ d, P d ↔ P d.symm) →
    (∀ f i, P (F.order ⟨f,i⟩) ↔ P (F.order ⟨f,faceSucc i⟩)) →
    ∀ d e, P d ↔ P e

/-- Genus-zero face map for a finite connected graph on at least three vertices. -/
def PlaneMap (F : FaceSystem G) : Prop :=
  DualConnected F ∧ Nat.card V + F.count = Nat.card G.edgeSet + 2

/-- The finite-subgraph characterization of planarity, using orientable
combinatorial embeddings of genus zero. Graphs with fewer than three
vertices need no certificate. -/
def Planar (G : SimpleGraph V) : Prop :=
  ∀ {U : Type u} [Finite U] (H : SimpleGraph U), Ordinary H G → H.Connected →
    3 ≤ Nat.card U → ∃ F : FaceSystem H, PlaneMap F

theorem Planar.induce (h : Planar G) (s : Set V) : Planar (G.induce s) := by
  rintro U _ H ⟨e,he⟩
  exact h H ⟨e.trans (Function.Embedding.subtype (· ∈ s)), he⟩

/-- The finite simple sphere triangulation interface for the circle packing theorem.
The given ordered triple specifies the outer face. -/
structure Sphere (G : SimpleGraph V) (a b c : V) : Prop where
  connected : G.Connected
  euler : Nat.card G.edgeSet + 6 = 3 * Nat.card V
  faces : ∃ t : V → V → V → Prop,
    t a b c ∧
    (∀ x y z, t x y z → t y z x) ∧
    (∀ x y z, t x y z → G.Adj x y) ∧
    (∀ x y, G.Adj x y → ∃! z, t x y z) ∧
    ∀ P : V → V → Prop, (∀ x y, P x y ↔ P y x) →
      (∀ x y z, t x y z → (P x y ↔ P y z)) →
      ∀ x y z w, G.Adj x y → G.Adj z w → (P x y ↔ P z w)

end PlanarHost
