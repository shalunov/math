import Ground1631
import Mathlib.Order.CompleteBooleanAlgebra

/-! §16.3.4(b). Full Boolean names of Cantor reals are their bit values.
"respects" imposes local functionality even on inputs agreeing only
below a condition. No regularity is required of either labelling. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace IU1634.Borel
open Cardinal IU1631
universe u
abbrev RealName (B : Type u) := ℕ → B
abbrev Decoder (B : Type u) := RealName B → RealName B → RealName B
abbrev Test (B : Type u) := RealName B → RealName B → B
variable {B : Type u} [CompleteBooleanAlgebra B]

def same (a b : B) : B := (a ⇨ b) ⊓ (b ⇨ a)

def equal (x y : RealName B) : B := ⨅ n, same (x n) (y n)

def respects (F : Decoder B) : B :=
  ⨅ x, ⨅ x', ⨅ y, ⨅ y', (equal x x' ⊓ equal y y') ⇨ equal (F x y) (F x' y')

def covers (κ : Cardinal.{u}) (F : Decoder B) : B :=
  ⨅ a : Color κ → Color κ → RealName B, ⨆ f : Color κ → RealName B,
    ⨆ g : Color κ → RealName B, ⨅ i, ⨅ j, equal (F (f i) (g j)) (a i j)

def universal (κ : Cardinal.{u}) (F : Decoder B) : B := respects F ⊓ covers κ F

def abstractTruth (κ : Cardinal.{u}) (B : Type u) [CompleteBooleanAlgebra B] : B :=
  ⨆ F : Decoder B, universal κ F

end IU1634.Borel
