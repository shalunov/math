import Cardinals1639
import Decoders1639
import IU156GroupHost

/-! §16.3.9. Ordinary ground hosts. In any stage satisfying the two
positive hypotheses the same implication works on every identity set.
These are ordinary typed group statements, with no forcing postulate. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root IU.Root.Packing IU.Root.Ch17.JointGroups.Boundary
namespace IU1639
universe u
variable {κ : Cardinal.{u}}

theorem single (hk : ℵ₀ ≤ κ) (hp : κ ^ ℵ₀ = κ)
    (hA : ArrayNumber 2 κ κ (Slot κ) ≤ 1) : HypothesisA κ := by
  let : Nonempty (Slot κ) := slot_nonempty hk
  obtain ⟨T,hT,hcov⟩ := (arrayCover_iff_number hk le_rfl 1).mpr hA
  obtain ⟨F,hF,_⟩ := hcov (fun _ => zeroSlot hk)
  refine ⟨hp,F,fun A => ?_⟩
  obtain ⟨H,hH,hAH⟩ := hcov A
  exact (mk_le_one_iff_set_subsingleton.mp hT hH hF) ▸ hAH

theorem prepared (ch : (2 : Cardinal.{u}) ^ ℵ₀ = ℵ₁)
    (G : GraphCode (ℵ_ 2 : Cardinal.{u}))
    (hg : ∀ X : GraphCode (ℵ_ 2 : Cardinal.{u}), Nonempty (X.graph ↪g G.graph)) :
    HypothesisA (ℵ_ 2 : Cardinal.{u}) := by
  obtain ⟨hp,hA⟩ := ground_packing ch succ_one.symm G hg
  exact single second_regular.1 hp hA

theorem stage_host (hk : ℵ₀ ≤ κ) (h : HypothesisA κ)
    (E : Equations) (hl : GroupLaw.{u} E) :
    ∃ (H : Type u) (_ : Group H), #H ≤ κ ∧ GroupModels E H ∧ ReceivesAll κ E H :=
  group_positive E hk hl h

/-- Counts for the last forcing, with the old values of the powers. -/
theorem preparation_counts (ch : (2 : Cardinal.{u}) ^ ℵ₀ = ℵ₁)
    (hp : (2 : Cardinal.{u}) ^ (ℵ_ 2) = ℵ_ 4) :
    (ℵ_ 2 : Cardinal.{u}) ^ ℵ₀ = ℵ_ 2 ∧ (ℵ_ 3 : Cardinal.{u}) ^ ℵ₀ = ℵ_ 3 ∧
    (ℵ_ 4 : Cardinal.{u}) ^ (ℵ_ 2) = ℵ_ 4 ∧
    ∀ q, HasSmallCover (Slot (ℵ_ 3 : Cardinal.{u})) (ℵ_ 2) q ↔ ℵ_ 3 ≤ q := by
  rw [← succ_two]
  exact ⟨ch_power ch, successor_power second_regular.1 (ch_power ch),
    theta_power second_regular.1 hp, support_cover second_regular.1⟩

end IU1639
