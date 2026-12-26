import Ground1631
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Data.Nat.Pairing

/-! §16.3.3. Boolean-valued Cantor space and the original fixed pattern.
A bit is its truth value in the complete Boolean algebra. A real is the
nice name of a subset of ω, with one truth value for each membership.
Hence a target below ranges over all subsets of the checked set E in the
extension. No bound on the cardinalities of E or the X i is imposed. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1633
open Cardinal IU1631
universe u

variable {B E I : Type u} {X : I → Type u}

def pattern [Nonempty I] (π : ∀ i, E → X i) : IU1631.System.{u} where
  decoder := PUnit.{u+1}
  label := I
  site _ := E
  domain := X
  slot _ := I
  used _ := inferInstance
  owner _ i := i
  project _ := π

def Ground (π : ∀ i, E → X i) {κ : Cardinal.{u}} (F : (I → Color κ) → Color κ) : Prop :=
  ∀ a : E → Color κ, ∃ f : ∀ i, X i → Color κ, ∀ x, a x = F (fun i => f i (π i x))

abbrev RealName (B : Type u) := ℕ → B
abbrev Test (B I : Type u) := (I → RealName B) → B

def row (r : RealName B) (n : ℕ) : RealName B := fun i => r (Nat.pair n i)
def bundle (f : ℕ → RealName B) : RealName B := fun j => f j.unpair.1 j.unpair.2

variable [CompleteBooleanAlgebra B]

def Agree (p : B) (x y : RealName B) : Prop := ∀ n, p ⊓ x n = p ⊓ y n

/-- Injection of checked κ into the Cantor reals. -/
def Lower (B : Type u) [CompleteBooleanAlgebra B] (κ : Cardinal.{u}) : Prop :=
  ∃ x : Color κ → RealName B, ∀ i j, i ≠ j → ∀ p, Agree p (x i) (x j) → p = ⊥

def Extensional (T : Test B I) : Prop :=
  ∀ (p : B) (x y : I → RealName B), (∀ i, Agree p (x i) (y i)) → p ⊓ T x = p ⊓ T y

def Universal (π : ∀ i, E → X i) (T : Test B I) : Prop :=
  ∀ a : E → B, ∃ f : ∀ i, X i → RealName B, ∀ x, a x = T (fun i => f i (π i x))

abbrev Cylinder (I : Type u) := Finset (I × ℕ × Bool)

def lit (v : B) (b : Bool) : B := if b then v else vᶜ

def hit (c : Cylinder I) (x : I → RealName B) : B :=
  ⨅ a : c, lit (x a.val.1 a.val.2.1) a.val.2.2

def openValue (w : Cylinder I → B) (x : I → RealName B) : B :=
  ⨆ c, w c ⊓ hit c x

/-- A name for a countable union of closed sets. Each open complement
has a name for a set of finite cylinders, given by its membership values. -/
def FSigma (T : Test B I) : Prop :=
  ∃ w : ℕ → Cylinder I → B, ∀ x, T x = ⨆ m, (openValue (w m) x)ᶜ

end IU1633
