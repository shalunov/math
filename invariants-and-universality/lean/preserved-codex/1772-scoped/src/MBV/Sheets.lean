import MBV.Capped

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section
universe u

namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
open SparseSpectrum
variable {P : Type u} [Preorder P] {r : Cardinal.{u}}
local notation "B" => PosetRO P
local notation "V" => DeltaCount.Stage r
local notation "I" => Index r

structure Sheets (P : Type u) [Preorder P] {r : Cardinal.{u}} (m : Levels r) where
  code : Index r → Type u
  table : ∀ i, code i → DeltaCount.Stage r → PosetRO P
  dense : ∀ i (f : DeltaCount.Stage r → PosetRO P), ∃ w : code i → PosetRO P,
    (⨆ j, w j) = ⊤ ∧ (∀ a b, a ≠ b → Disjoint (w a) (w b)) ∧
      ∀ j y, m.rank y ≤ i → w j ⊓ f y = w j ⊓ table i j y
  local_size : ∀ i, #(Σ x : {x // m.rank x ≤ i}, Index r × code (m.rank x.val)) < r
  size : #(Σ x, Index r × code (m.rank x)) = r

abbrev Portals {m : Levels r} (t : Sheets P m) := Σ x, I × t.code (m.rank x)
end MixedBV
