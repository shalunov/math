import MBV.Endpoint

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
noncomputable section
universe u

namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {P I : Type u} [Preorder P] {ρ : Cardinal.{u}}
local notation "B" => PosetRO P
local notation "V" => DeltaCount.Stage ρ

/-- Exactly the data read by the lower-bound half of the root calculation. -/
structure RootFrame (b : I → Cardinal.{u})
    (G : ∀ i, BooleanSimpleGraph B (DeltaCount.Stage (b i)))
    (X : BooleanSimpleGraph B V) where
  root : V
  stem : I → V
  leaf : ∀ i, DeltaCount.Stage (b i) → V
  inj : ∀ i, Function.Injective (leaf i)
  from_root : ∀ i, X.bit root (stem i) = ⊤
  from_stem : ∀ i x, X.bit (stem i) (leaf i x) = ⊤
  pattern : ∀ i x y, X.bit (leaf i x) (leaf i y) = (G i).bit x y
  root_bound : #{y | X.bit root y ≠ ⊥} ≤ #I
  stem_bound : ∀ i, #{y | X.bit (stem i) y ≠ ⊥} ≤ b i

/-- A matching of a host vertex's ambient neighborhood into that of its
preimage, on the Boolean piece where the pair is assigned. The forward
injection is already part of the induced embedding. -/
def ReverseNeighbors {W : Type u} (c : B) (G H : BooleanSimpleGraph B W) (x v : W) : Prop :=
  ∃ g : W → W → B, (∀ y, c ⊓ H.bit v y ≤ ⨆ z, g y z ⊓ G.bit x z) ∧
    (∀ y y' z, y ≠ y' → c ⊓ g y z ⊓ g y' z = ⊥) ∧
    ∀ y z z', z ≠ z' → c ⊓ g y z ⊓ g y z' = ⊥

def ValMapAt {W : Type u} (c : B) (G H : BooleanSimpleGraph B W) (f : W → W → B) : Prop :=
  MapAt c G H f ∧ ∀ x v, ReverseNeighbors (c ⊓ f x v) G H x v

end MixedBV
end
