import MBV.FilFrame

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
local notation "I" => CardTail ρ k true
variable {W : Type u} {θ : Cardinal.{u}}
local notation "S" => DeltaCount.Stage

/-- Adjacencies among the used ordinary names, with every unused name isolated. -/
def FirstHost.induced (H : FirstHost P ρ k W) (used : W → B) : BooleanSimpleGraph B W where
  bit x y := used x ⊓ used y ⊓ H.graph.bit x y
  symm x y := by rw [inf_comm (used x),H.graph.symm]
  loopless x := by rw [H.graph.loopless,inf_bot_eq]

/-- Numerical and agreement data of the list construction, local to entry b.
The optional label distinguishes earlier names from copies at this entry. -/
structure ListBook (H : FirstHost P ρ k W) (θ : Cardinal.{u}) (i : I) where
  valid : W → S (entry i) → B
  allow : W → S (entry i) → W × Option (S (entry i)) → B
  single : ∀ x, H.node x = i → entry i ≤ H.val x →
    ∀ j l, j ≠ l → Disjoint (valid x j) (valid x l)
  small : ∀ x, H.node x = i → H.val x < entry i →
    ∀ j, ShortMenu (max θ (H.val x)) (allow x j)
  bottom : ∀ x, H.node x = i → H.val x < θ →
    ∀ j y l m, l ≠ m → Disjoint (allow x j (y,some l)) (allow x j (y,some m))
  realize : ∀ used : W → B,
    (∀ x, upperDegree ((H.induced used).bit x) (S (H.val x)) = ⊤) →
    ∃ pick : W → S (entry i) → B, Functional pick ∧
      (∀ x, H.node x = i → ∀ j, used x ⊓ pick x j ≤ valid x j) ∧
      (∀ x, H.node x = i → ∀ j y, H.lvl y < entry i →
        pick x j ⊓ (H.induced used).bit x y ≤ allow x j (y,none)) ∧
      (∀ x, H.node x = i → ∀ j y, H.node y = i → ∀ l,
        pick x j ⊓ pick y l ⊓ (H.induced used).bit x y ≤ allow x j (y,some l)) ∧
      (∀ x, H.node x = i → H.val x < θ →
        ∀ j y l, used x ⊓ pick x j ⊓ allow x j (y,l) ≤ used y)

#print axioms FirstHost.induced
#print axioms ListBook
end MixedBV
end
