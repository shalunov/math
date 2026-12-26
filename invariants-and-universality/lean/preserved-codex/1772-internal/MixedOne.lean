import MixedEvidence
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV.Internal
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {P : Type u} [Preorder P] {J K : Type u} {r : Cardinal.{u}}
local notation "B" => PosetRO P
local notation "N" => Name B
local notation "V" => DeltaCount.Stage r
local notation "L" => (ordLabel r.ord)
local notation "M" => BooleanSimpleGraph B V
variable {c d : PosetRO P}


variable {m : Mode r} {a b : PosetRO P}
variable {U D T H E x y z w R : Name (PosetRO P)}


theorem selectOne (f : N → B)
    (ext : ∀ (i j : N) (b : B), b ≤ f i → b ≤ beq j i → b ≤ f j) :
    ∃ i, (⨆ j, f j) ≤ f i := by
  obtain ⟨i,_,hi⟩ := selectTwo (fun i _ => f i) (fun i _ j _ b h e _ => ext i j b h e)
  have step (j : N) : f j ≤ ⨆ _ : N, f j := le_iSup (fun _ : N => f j) empty
  have le : (⨆ j, f j) ≤ ⨆ j, ⨆ _ : N, f j := iSup_mono step
  exact ⟨i,le.trans hi⟩
end MixedBV.Internal
end
