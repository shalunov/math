import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Pi

/-! Products on actual powers and closed linear subspaces. -/
namespace Blocks
universe u
variable {k A : Type u} [Field k] [AddCommGroup A] [Module k A]

def piMul (m : A →ₗ[k] A →ₗ[k] A) (S : Type u) :
    (S → A) →ₗ[k] (S → A) →ₗ[k] (S → A) :=
  LinearMap.mk₂ k (fun x y i => m (x i) (y i))
    (fun x y z => funext fun i => by simp)
    (fun r x y => funext fun i => by simp)
    (fun x y z => funext fun i => by simp)
    (fun r x y => funext fun i => by simp)

def subMul (m : A →ₗ[k] A →ₗ[k] A) (U : Submodule k A)
    (h : ∀ x ∈ U, ∀ y ∈ U, m x y ∈ U) : U →ₗ[k] U →ₗ[k] U :=
  LinearMap.mk₂ k (fun x y => (⟨m x.val y.val, h _ x.property _ y.property⟩ : U))
    (fun x y z => Subtype.ext (by simp))
    (fun r x y => Subtype.ext (by simp))
    (fun x y z => Subtype.ext (by simp))
    (fun r x y => Subtype.ext (by simp))

end Blocks
