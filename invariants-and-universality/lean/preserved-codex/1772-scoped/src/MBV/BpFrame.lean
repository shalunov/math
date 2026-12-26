import MBV.FilJoin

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
variable {I : Type u}

/-- A checked bipartition with a common neighbor for each pair on
one side, and a missing cross edge. Only the witnesses use this layout. -/
structure BipLayout (X : BooleanSimpleGraph B V) where
  side : V → Bool
  split : ∀ x y, side x = side y → X.bit x y = ⊥
  common : ∀ x y, side x = side y → ∃ z, X.bit x z = ⊤ ∧ X.bit y z = ⊤
  far : ∃ x y, side x ≠ side y ∧ X.bit x y = ⊥

/-- The two anchors and the paired principal vertices in the tuple test. -/
structure BipBlockRead (b : I → Cardinal.{u})
    (G : ∀ i, BooleanSimpleGraph B (DeltaCount.Stage (b i)))
    (X : BooleanSimpleGraph B V) where
  root : V
  a : I → V
  c : I → V
  left : ∀ i, DeltaCount.Stage (b i) → V
  right : ∀ i, DeltaCount.Stage (b i) → V
  inj : ∀ i, Function.Injective (left i)
  first : ∀ i, X.bit root (a i) = ⊤
  second : ∀ i, X.bit (a i) (c i) = ⊤
  onLeft : ∀ i x, X.bit (c i) (left i x) = ⊤
  onRight : ∀ i x, X.bit (a i) (right i x) = ⊤
  cross : ∀ i x y, X.bit (left i x) (right i y) = (G i).bit x y
  rootSmall : ∀ i, #{y | X.bit root y ≠ ⊥} ≤ b i
  aSmall : ∀ i, #{y | X.bit (a i) y ≠ ⊥} ≤ b i
  cSmall : ∀ i, #{y | X.bit (c i) y ≠ ⊥} ≤ b i
  aFill : ∀ i, ∃ e : DeltaCount.Stage (b i) ↪ V, ∀ y, X.bit (a i) (e y) = ⊤
  cFill : ∀ i, ∃ e : DeltaCount.Stage (b i) ↪ V, ∀ y, X.bit (c i) (e y) = ⊤

#print axioms BipLayout
#print axioms BipBlockRead
end MixedBV
end
