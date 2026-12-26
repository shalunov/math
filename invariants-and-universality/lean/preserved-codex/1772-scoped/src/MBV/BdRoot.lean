import MBV.FoJoin

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {ρ k : Cardinal.{u}} {P : Type u} [Preorder P]
local notation "V" => DeltaCount.Stage ρ
local notation "B" => PosetRO P
local notation "N" => Name B
namespace Wood

/-- Orient a forest from one root in each component, with reachability
expressed by closure under all downward edges. -/
structure Rooted (G : BooleanSimpleGraph B V) where
  down : V → V → B
  root : V → B
  edges : ∀ x y, G.bit x y = down x y ⊔ down y x
  one : ∀ x y z, x ≠ y → Disjoint (down x z) (down y z)
  first : ∀ x y, Disjoint (root y) (down x y)
  rev : ∀ x y, Disjoint (down x y) (down y x)
  reach : ∀ D : V → B, (∀ x, root x ≤ D x) →
    (∀ x y, D x ⊓ down x y ≤ D y) → ∀ x, D x = ⊤

#print axioms Rooted
end Wood
end MixedBV
end
