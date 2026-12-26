import Spectrum1638
import Family1638

/-! Invariants and Universality, §16.3.8, Cohen spectrum (uni:cohen).
Printed revision 6fcbf322f7427c66d562949b1380a8b2cf5c36c9, lines 3458–3498.
The only hypotheses are the three ground bounds and the ground power equation. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1638
open Cardinal EastonGround IU1637Cohen IU.Root.Packing
universe u
variable {lam κ θ : Cardinal.{u}}

/-- Theorem 16.3.8. The two least-length assertions have Boolean value top,
and the resulting numbers agree with the ground maximum on every positive
piece of the ordinary Cohen completion. -/
theorem cohen (hl : ℵ₀ < lam) (hlk : lam ≤ κ) (hkt : κ ≤ θ) (hpow : κ ^ ℵ₀ = κ) :
    ∀ r : ℕ, 2 ≤ r →
      (∀ p : PosetRO (AddPoset ℵ₀ θ), ⊥ < p →
        WU p r lam κ 2 = WU p r lam κ κ ∧
        WU p r lam κ κ = max (ArrayNumber 2 lam κ (Slot κ)) (IU1637.cover θ κ lam)) ∧
      WleastTruth (PosetRO (AddPoset ℵ₀ θ)) r lam κ 2
        (max (ArrayNumber 2 lam κ (Slot κ)) (IU1637.cover θ κ lam)) = ⊤ ∧
      WleastTruth (PosetRO (AddPoset ℵ₀ θ)) r lam κ κ
        (max (ArrayNumber 2 lam κ (Slot κ)) (IU1637.cover θ κ lam)) = ⊤ := by
  rw [← C_eq_cover hlk θ]
  exact cohen_of_addLower hl hlk hkt hpow (IU1637.omitted_coordinate_and_add ℵ₀ lam κ θ).2

/-- In particular the two numbers at the maximum Boolean value, with
no positivity hypothesis required of the caller. -/
theorem cohen_top (hl : ℵ₀ < lam) (hlk : lam ≤ κ) (hkt : κ ≤ θ) (hpow : κ ^ ℵ₀ = κ)
    (r : ℕ) (hr : 2 ≤ r) :
    WU (⊤ : AddRO θ) r lam κ 2 = WU (⊤ : AddRO θ) r lam κ κ ∧
    WU (⊤ : AddRO θ) r lam κ κ = max (ArrayNumber 2 lam κ (Slot κ)) (IU1637.cover θ κ lam) := by
  have e : AddPoset ℵ₀ θ := blank le_rfl
  have hp : ⊥ < (⊤ : AddRO θ) := (bot_lt_iff_ne_bot.2 (positive e)).trans_le le_top
  exact (cohen hl hlk hkt hpow r hr).1 ⊤ hp

/-- For arbitrary W-name sets of host graphs under the public size
predicate, exactly the same budgets work for both palettes. -/
theorem cohen_families (hl : ℵ₀ < lam) (hlk : lam ≤ κ) (hkt : κ ≤ θ) (hpow : κ ^ ℵ₀ = κ)
    (r : ℕ) (hr : 2 ≤ r) (p : AddRO θ) (hp : ⊥ < p) (τ : Cardinal.{u}) :
    (p ≤ WfamilyTruth (AddRO θ) r lam κ 2 τ ↔
      max (ArrayNumber 2 lam κ (Slot κ)) (IU1637.cover θ κ lam) ≤ τ) ∧
    (p ≤ WfamilyTruth (AddRO θ) r lam κ κ τ ↔
      max (ArrayNumber 2 lam κ (Slot κ)) (IU1637.cover θ κ lam) ≤ τ) := by
  let h : Radii ℵ₀ lam κ θ := ⟨Order.succ_le_of_lt hl,hlk,hkt⟩
  have hs := spectrum_of_addLower h hpow
    (IU1637.omitted_coordinate_and_add ℵ₀ lam κ θ).2 hr p hp
  let z := zeroSlot (hl.le.trans hlk)
  rw [← C_eq_cover hlk θ]
  exact ⟨(family_iff_Budget z (bitSlotEquiv ⟨false⟩)).trans
      (budget_bits_iff.symm.trans (hs.binary_iff τ)),
    (family_iff_Budget z z).trans (hs.full_iff τ)⟩

end IU1638
end
#print axioms IU1638.cohen
#print axioms IU1638.cohen_top
#print axioms IU1638.cohen_families
