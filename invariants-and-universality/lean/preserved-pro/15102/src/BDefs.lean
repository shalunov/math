import WAlgebraWidth
import Mathlib.Data.Fin.Tuple.Basic

namespace Blocks
universe u
open Cardinal

/-- Terms in the signature of k-vector spaces with one bilinear operation.
Every finite identity can have its variables named by natural numbers. -/
inductive Term (k : Type u) where
  | var : ℕ → Term k
  | zero : Term k
  | add : Term k → Term k → Term k
  | smul : k → Term k → Term k
  | mul : Term k → Term k → Term k

variable {k A : Type u} [Field k] [AddCommGroup A] [Module k A]

def eval (m : A →ₗ[k] A →ₗ[k] A) (v : ℕ → A) : Term k → A
  | .var i => v i
  | .zero => 0
  | .add x y => eval m v x + eval m v y
  | .smul a x => a • eval m v x
  | .mul x y => m (eval m v x) (eval m v y)

def Models (lie : Bool) (T : Set (Term k × Term k)) (m : A →ₗ[k] A →ₗ[k] A) : Prop :=
  Width.Law lie m ∧ ∀ e ∈ T, ∀ v : ℕ → A, eval m v e.1 = eval m v e.2

/-- Index n is length c = n+1. -/
def word (m : A →ₗ[k] A →ₗ[k] A) : (n : ℕ) → (Fin (n+1) → A) → A
  | 0,v => v 0
  | n+1,v => m (word m n (Fin.init v)) (v (Fin.last _))

def TopLayer (m : A →ₗ[k] A →ₗ[k] A) (n : ℕ) : Submodule k A :=
  Submodule.span k (Set.range (word m n))

def Ann (m : A →ₗ[k] A →ₗ[k] A) (S : Submodule k A) : Prop :=
  ∀ x ∈ S, ∀ y, m x y = 0 ∧ m y x = 0

def Member (lie : Bool) (T : Set (Term k × Term k)) (n : ℕ) (μ : Cardinal.{u})
    (m : A →ₗ[k] A →ₗ[k] A) : Prop :=
  Models lie T m ∧ ∃ (Q : Type u) (_a : AddCommGroup Q) (_m : Module k Q)
    (q : Q →ₗ[k] Q →ₗ[k] Q) (π : A →ₗ[k] Q),
    Function.Surjective π ∧ (∀ x y, π (m x y) = q (π x) (π y)) ∧
    Ann m (LinearMap.ker π) ∧ (∀ v, word q n v = 0) ∧
    ∃ (J B : Type u) (g : J → Q) (b : J → B),
      Width.AlgGenerates q g ∧ Width.BlockDeletes q g b ∧ ∀ i, #{j | b j = i} ≤ μ

def Exact (lie : Bool) (T : Set (Term k × Term k)) (n : ℕ) : Prop :=
  (∀ (M : Type u) [AddCommGroup M] [Module k M] (m : M →ₗ[k] M →ₗ[k] M),
    Models lie T m → ∀ v, word m (n+1) v = 0) ∧
  (∃ (M : Type u) (_a : AddCommGroup M) (_s : Module k M)
    (m : M →ₗ[k] M →ₗ[k] M), Models lie T m ∧ ∃ v, word m n v ≠ 0)

theorem word_zero (m : A →ₗ[k] A →ₗ[k] A) (n : ℕ) (v : Fin (n+1) → A)
    (i : Fin (n+1)) (h : v i = 0) : word m n v = 0 := by
  induction n with
  | zero =>
    rw [word, Subsingleton.elim (0 : Fin 1) i, h]
  | succ n ih =>
    rw [word]
    cases i using Fin.lastCases with
    | last => rw [h, map_zero]
    | cast j =>
      have hj : Fin.init v j = 0 := h
      rw [ih _ j hj, map_zero]
      rfl

end Blocks
