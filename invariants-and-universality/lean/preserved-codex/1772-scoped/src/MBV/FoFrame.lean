import MBV.BpJoin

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
variable {W : Type u}

/-- The finite induced subgraph characterization of forests. Every
nonempty finite restriction has a vertex of degree at most one. -/
def Acyclic (G : BooleanSimpleGraph B W) (d : B) : Prop :=
  ∀ T : Finset W, T.Nonempty → d ≤
    ⨆ x : T, ⨅ y : T, ⨅ z : T, ⨅ _ : y ≠ z, (G.bit x.val y.val ⊓ G.bit x.val z.val)ᶜ

#print Acyclic
#print axioms Acyclic
end Wood
end MixedBV
end
