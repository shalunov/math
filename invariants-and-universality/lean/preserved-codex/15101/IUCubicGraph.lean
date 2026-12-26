import IUCubicCore

/-!
# Central extensions in graph coordinates

An edge has a chosen orientation. The joint projection is onto the direct sum
of the vertex and edge lines. The two bracket formulas say exactly that it
preserves the graph bracket. Its kernel is central. The coordinate types and
the host have no cardinality restriction.
-/
noncomputable section
universe u v w r

namespace IUCubic

structure GraphExtension (K : Type u) [Field K] (H : Type w) [LieRing H] [LieAlgebra K H]
    (I E : Type r) where
  s : E → I
  d : E → I
  loop : ∀ e, s e ≠ d e
  unique : ∀ e f, s e = s f → d e = d f → e = f
  oriented : ∀ e f, s e = d f → d e ≠ s f
  vertex : I → Module.Dual K H
  edge : E → Module.Dual K H
  vertex_finite : ∀ x, (Function.support fun i => vertex i x).Finite
  edge_finite : ∀ x, (Function.support fun e => edge e x).Finite
  onto : ∀ (a : I → K) (b : E → K), (Function.support a).Finite → (Function.support b).Finite →
    ∃ x, (∀ i, vertex i x = a i) ∧ (∀ e, edge e x = b e)
  vertex_lie : ∀ i (x y : H), vertex i ⁅x,y⁆ = 0
  edge_lie : ∀ e (x y : H), edge e ⁅x,y⁆ =
    vertex (s e) x * vertex (d e) y - vertex (s e) y * vertex (d e) x
  central : ∀ x, (∀ i, vertex i x = 0) → (∀ e, edge e x = 0) → ∀ y : H, ⁅x,y⁆ = 0

/-- Existence of an ordinary injective Lie homomorphism into an extension.
    The optional dimension constraint concerns the entire host. -/
def Embeds (K : Type u) [Field K] (L : Type v) [LieRing L] [LieAlgebra K L]
    (finiteHost : Bool := false) : Prop :=
  ∃ (H : Type (max u v w)) (_ : LieRing H) (_ : LieAlgebra K H)
    (I E : Type r), Nonempty (GraphExtension K H I E) ∧
    (finiteHost = true → FiniteDimensional K H) ∧
    ∃ f : L →ₗ⁅K⁆ H, Function.Injective f

end IUCubic
