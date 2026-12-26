import API1638

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1638
open Cardinal EastonGround IU1637Cohen IU1632 IU.Root.Packing
universe u
variable {b θ : Cardinal.{u}}

abbrev BitTable (θ b : Cardinal.{u}) := Slot b → Slot b → RO θ
abbrev Lab (θ b : Cardinal.{u}) := Index (RO θ) (Slot b)

/-- The positive and negative decisions at the same row and column labels. -/
def Trace (p : RO θ) (H : BitTable θ b) (f g : Lab θ b) (d : RO θ) : Prop :=
  ∀ i k, (p ⊓ f.piece i ⊓ g.piece k ⊓ d ≤ H i k) ∧
    (p ⊓ f.piece i ⊓ g.piece k ⊓ dᶜ ≤ (H i k)ᶜ)
end IU1638
