import MBV.CrossEdges

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1400000
noncomputable section
universe u

namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name

variable {P V : Type u} [Preorder P]
local notation "B" => PosetRO P

structure MapAt (c : B) (G H : BooleanSimpleGraph B V) (f : V → V → B) : Prop where
  total : ∀ x, c ≤ ⨆ i, f x i
  unique : ∀ x i j, i ≠ j → c ⊓ f x i ⊓ f x j = ⊥
  inj : ∀ x y i, x ≠ y → c ⊓ f x i ⊓ f y i = ⊥
  signs : ∀ x y i j, c ⊓ f x i ⊓ f y j ⊓ G.bit x y = c ⊓ f x i ⊓ f y j ⊓ H.bit i j

def MatrixCover (V J : Type u) (p : P) : Prop :=
  ∃ H : J → BooleanSimpleGraph B V, ∀ G : BooleanSimpleGraph B V, ∀ q ≤ p,
    ∃ r ≤ q, ∃ j, ∃ f : V → V → B, MapAt (condition r) G (H j) f
end MixedBV
