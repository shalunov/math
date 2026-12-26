import ReflectionMix
import Ground1631

/-! §16.4.5. Ordinal-indexed covering problems in the Boolean extension.
A value of a checked type X is a partition of unity, i.e. a name modulo
forced equality (Colors1631). A function on names must respect equality
on every Boolean piece. A truth value is a name for a bit.
The variables for guests range over complete arrays of names. Asking for
refinements below every positive condition is the join semantics for
existential witnesses. A *single* index must work on the entire guest. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645
open Cardinal IU1631 IU1632
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B] {a κ : Cardinal.{u}}

abbrev Val (B : Type u) [CompleteBooleanAlgebra B] (κ : Cardinal.{u}) :=
  Index B (Color κ)

structure Problem (B : Type u) [CompleteBooleanAlgebra B] where
  Guest : Type u
  Host : Type u
  guest : B → Guest → Prop
  host : B → Host → Prop
  fits : B → Guest → Host → Prop

namespace Problem
variable (P : Problem B)

def Cover (τ : Ordinal.{u}) (p : B) : Prop :=
  ∃ L : τ.ToType → P.Host, (∀ j, P.host p (L j)) ∧
    ∀ q : B, ⊥ < q → q ≤ p → ∀ G, P.guest q G →
      ∃ r : B, ⊥ < r ∧ r ≤ q ∧ ∃ j, P.fits r G (L j)

def value (p : B) := IU1631.System.number (fun τ => P.Cover τ p)

structure Exact (μ : Cardinal.{u}) : Prop where
  attained : P.Cover μ.ord ⊤
  shorter : ∀ τ : Ordinal.{u}, τ < μ.ord → ∀ p : B, ⊥ < p → ¬ P.Cover τ p
  number : ∀ p : B, ⊥ < p → P.value p = ↑μ

/-- A construction on one guest and one host. No list or universality
number occurs in the hypotheses of the construction. -/
def Coding (Q : Problem B) : Prop :=
  ∀ p : B, ∃ recv : P.Host → Q.Host,
    (∀ H, P.host p H → Q.host p (recv H)) ∧
    ∀ q : B, ⊥ < q → q ≤ p → ∀ G, Q.guest q G →
      ∃ t : B, ⊥ < t ∧ t ≤ q ∧ ∃ A, P.guest t A ∧
        ∀ H, P.host p H → ∀ r : B, ⊥ < r → r ≤ t → P.fits r A H →
          ∃ s : B, ⊥ < s ∧ s ≤ r ∧ Q.fits s G (recv H)

end Problem

abbrev Lab (B I : Type u) [CompleteBooleanAlgebra B] (a κ : Cardinal.{u}) :=
  I → Color a → Val B κ

structure BitHost (B I : Type u) [CompleteBooleanAlgebra B] (κ : Cardinal.{u}) where
  run : (I → Val B κ) → B
  congr : ∀ p : B, ∀ x y, (∀ i, p ≤ (x i).agree (y i)) → p ⊓ run x = p ⊓ run y

structure WeakHost (B I : Type u) [CompleteBooleanAlgebra B] (κ : Cardinal.{u}) where
  run : (I → Val B κ) → Val B κ
  congr : ∀ p : B, ∀ x y, (∀ i, p ≤ (x i).agree (y i)) → p ≤ (run x).agree (run y)

/-- Injection on moving outputs, required to preserve and reflect
equality on all parts of the current condition. -/
def Injects (p : B) (e : Val B a → Val B κ) : Prop :=
  ∀ x y, p ⊓ (e x).agree (e y) = p ⊓ x.agree y

def bits (B I : Type u) [CompleteBooleanAlgebra B] (a κ : Cardinal.{u}) : Problem B where
  Guest := (I → Color a) → B
  Host := BitHost B I κ
  guest _ _ := True
  host _ _ := True
  fits p A H := ∃ f : Lab B I a κ,
    ∀ x, p ⊓ H.run (fun i => f i (x i)) = p ⊓ A x

def weak (B I : Type u) [CompleteBooleanAlgebra B] (a κ : Cardinal.{u}) : Problem B where
  Guest := (I → Color a) → Val B a
  Host := WeakHost B I κ
  guest _ _ := True
  host _ _ := True
  fits p A H := ∃ (f : Lab B I a κ) (e : Val B a → Val B κ), Injects p e ∧
    ∀ x, p ≤ (H.run (fun i => f i (x i))).agree (e (A x))

abbrev Axis (r : ℕ) := ULift.{u} (Fin r)

end IU1645
end
