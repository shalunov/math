import IU17141.Common
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! The face walks of a simple connected plane graph on at least three vertices.
A dart records a directed occurrence, even when the boundary repeats a vertex. -/

namespace PlanarHost
universe u

/-- The cyclic successor on the boundary of a polygon. -/
def faceSucc {m : ℕ} (i : Fin m) : Fin m :=
  if h : i.val + 1 < m then ⟨i.val + 1, h⟩ else ⟨0, Nat.zero_lt_of_lt i.isLt⟩

/-- A partition of the darts into oriented, closed walks of length at least
three. Conditions on the rotation at a vertex and on the genus are separate. -/
structure FaceSystem {V : Type u} (G : SimpleGraph V) where
  count : ℕ
  nonempty : 0 < count
  len : Fin count → ℕ
  ge : ∀ f, 3 ≤ len f
  order : (Σ i, Fin (len i)) ≃ G.Dart
  next : ∀ f i, (order ⟨f,i⟩).snd = (order ⟨f,faceSucc i⟩).fst

theorem dart_card {V : Type u} (H : SimpleGraph V) [Finite V] :
    Nat.card H.Dart = 2 * Nat.card H.edgeSet := by
  classical
  let := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    SimpleGraph.dart_card_eq_twice_card_edges, SimpleGraph.edgeFinset_card]

end PlanarHost
