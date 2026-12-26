import IUPrinted15121ActualModularAbelianDifferenceTerm
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Finite

open scoped Cardinal
namespace InvariantsUniversality.ResidualDetector.Whole
universe u v w
noncomputable section
variable {σ : Signature.{v}} {A : Type u} [AlgebraOf σ A]

/-- A distinct pair collapsed by every nonzero congruence. -/
def SI (σ : Signature.{v}) (A : Type u) [AlgebraOf σ A] : Prop :=
  ∃ a b : A, a ≠ b ∧ ∀ c : Congruence σ A, (∃ x y, x ≠ y ∧ c.Rel x y) → c.Rel a b

/-- One cardinal bounds every SI member in the carrier universe. -/
def RS (E : Set (Equation σ)) : Prop :=
  ∃ κ : Cardinal.{u}, ∀ (A : Type u) [AlgebraOf σ A], ModelsEquations E A → SI σ A → #A ≤ κ

def SmallSI (E : Set (Equation σ)) : Prop :=
  ∃ m : ℕ, ∀ (A : Type u) [AlgebraOf σ A], ModelsEquations E A → SI σ A →
    Finite A ∧ Nat.card A ≤ m

/-- All the generators are models and their common equations hold in every model. -/
def Generates {n : ℕ} (E : Set (Equation σ)) (G : Fin n → Type u) [∀ i, AlgebraOf σ (G i)] : Prop :=
  (∀ i, ModelsEquations E (G i)) ∧
  ∀ (A : Type u) [AlgebraOf σ A], ModelsEquations E A → ∀ e : Equation σ,
    (∀ i, ∀ a : Fin e.arity → G i, e.left.eval a = e.right.eval a) →
    ∀ a : Fin e.arity → A, e.left.eval a = e.right.eval a

/-- The subalgebra of two-by-two term matrices on congruence pairs. -/
inductive Mat (α β : Congruence σ A) : A → A → A → A → Prop
  | row {a b} : α.Rel a b → Mat α β a a b b
  | col {a b} : β.Rel a b → Mat α β a b a b
  | app (o : σ.Op) (a b c d : Fin (σ.arity o) → A)
      (h : ∀ i, Mat α β (a i) (b i) (c i) (d i)) :
      Mat α β (AlgebraOf.eval o a) (AlgebraOf.eval o b) (AlgebraOf.eval o c) (AlgebraOf.eval o d)

def C (α β : Congruence σ A) : Prop :=
  ∀ ⦃a b c d⦄, Mat α β a b c d → a = b → c = d

theorem Mat.term {α β : Congruence σ A} {V : Type w} (t : Term σ V) (a b c d : V → A)
    (h : ∀ i, Mat α β (a i) (b i) (c i) (d i)) :
    Mat α β (t.eval a) (t.eval b) (t.eval c) (t.eval d) := by
  induction t with
  | var i => exact h i
  | app o ts ih => exact Mat.app o _ _ _ _ ih

theorem term_rel (α : Congruence σ A) {V : Type w} (t : Term σ V) (a b : V → A)
    (h : ∀ i, α.Rel (a i) (b i)) : α.Rel (t.eval a) (t.eval b) := by
  induction t with
  | var i => exact h i
  | app o ts ih => exact α.compatible o _ _ ih

abbrev Pair (γ : Congruence σ A) := {p : A × A // γ.Rel p.1 p.2}

instance pairAlgebra (γ : Congruence σ A) : AlgebraOf σ (Pair γ) where
  eval o a := ⟨(AlgebraOf.eval o (fun i => (a i).val.1), AlgebraOf.eval o (fun i => (a i).val.2)),
    γ.compatible o _ _ (fun i => (a i).property)⟩

end
end InvariantsUniversality.ResidualDetector.Whole
