import BHost

/-! Small indices for all realized presentations inside a fixed vector space.
Both the lifted and the quotient values are recorded. -/
namespace Blocks
universe u

structure Sheet (k D B L : Type u) [Field k] [AddCommGroup D] [Module k D] where
  U : Submodule k D
  op : U →ₗ[k] U →ₗ[k] U
  g : B × L → U
  region : Set B
  base : U →ₗ[k] D

namespace Sheet
variable {k D B L : Type u} [Field k] [AddCommGroup D] [Module k D]

def alg (P : Sheet k D B L) : Algebra k := ⟨P.U, inferInstance, inferInstance, P.op⟩

def Good (P : Sheet k D B L) (lie : Bool) (T : Set (Term k × Term k)) (n : ℕ) : Prop :=
  Models lie T P.op ∧ Width.AlgGenerates P.op P.g ∧
  (∀ j : B × L, j.1 ∉ P.region → P.g j = 0) ∧
  ∃ (Q : Algebra k) (π : P.U →ₗ[k] Q.V), Function.Surjective π ∧
    (∀ x y, π (P.op x y) = Q.op (π x) (π y)) ∧
    Ann P.op (LinearMap.ker π) ∧ (∀ v, word Q.op n v = 0) ∧
    Width.BlockDeletes Q.op (π ∘ P.g) Prod.fst ∧ (∀ x, P.base x = 0 ↔ π x = 0)

def data (P : Sheet k D B L) : P.U →ₗ[k] D × D := P.U.subtype.prod P.base

def entry (P : Sheet k D B L) (r : ℕ) (v : Fin (r+1) → B × L) : D × D :=
  P.data (word P.op r (P.g ∘ v))

end Sheet
end Blocks
