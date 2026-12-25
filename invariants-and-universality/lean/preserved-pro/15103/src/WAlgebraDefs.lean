import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.SetTheory.Cardinal.Arithmetic

universe u
namespace Width
def AlgDiag {k A : Type u} [Field k] [AddCommGroup A] [Module k A]
    (m : A →ₗ[k] A →ₗ[k] A) (I : Type u) : Prop :=
  ∃ (a b : I → A) (w t : A), (∀ i, m (a i) (b i) = w) ∧
    (∀ i j, i ≠ j → m (a i) (b j) = 0) ∧ m w t ≠ 0
end Width
