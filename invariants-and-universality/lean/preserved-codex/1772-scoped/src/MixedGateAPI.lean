import MixedGatePrefixMask
import MixedStageDTwo

/-! Interface for the stage builder. Every required parameter is computed
before the stage. No field specifies a witness, decision or density result. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
universe u
namespace MixedSupport.Gate
open Set Order Cardinal Ordinal EastonGround EastonBV EastonBV.Name LockedRows ShelahActual IU1635
open DeltaCount (Stage)
variable {θ ν : Cardinal.{u}} {g : Gates θ ν}
local notation "T" => Stage θ
local notation "V" => Stage (succ ν)
local notation "P" => Prep θ ν
local notation "B" => PosetRO P
local notation "L" => (ordLabel (Cardinal.ord (succ ν)))

theorem captures_iff (F : Realization g) : Captures F ↔
    ∀ t, (∀ e, mem (check (ordPreset (succ ν).ord)) (F.chain t e).hull = ⊤) ∧
      ∀ e x y, ordinalTrace L (F.chain t e).hull x ⊓ ordinalTrace L (F.chain t e).hull y ≤
        mem (prefixMask t (beforeSet g t) (fun j => F.height j.val) (F.guest t) (x,y))
          (F.chain t e).hull := by
  simp only [Captures,sourceMask_eq_prefixMask]

#check prefix_parameter_chain
#check lifted_stages
#print axioms prefix_parameter_chain
#print axioms captures_iff
#print axioms lifted_stages
end MixedSupport.Gate
