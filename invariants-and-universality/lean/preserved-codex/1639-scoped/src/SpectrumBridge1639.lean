import Cohen1638
import TransferBridge1639
/-! §16.3.9. Specialize §16.3.8 at λ = κ and θ = κ⁺. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal EastonGround IU.Root IU.Root.Packing IU1638
open IU.Root.Ch17.JointGroups.Boundary
namespace IU1639
universe u
variable {κ : Cardinal.{u}}

theorem ground_cover (hk : ℵ₀ ≤ κ) :
    IU1637.cover (Order.succ κ) κ κ = Order.succ κ := by
  have h := support_cover hk (Order.succ κ)
  rw [hasSmallCover_iff_family] at h
  obtain ⟨J,A,hJ,ha⟩ := h.mpr le_rfl
  apply le_antisymm
  · refine le_trans (IU1637.cover_le (M := J) ?_) hJ
    exact ⟨fun j => (A j).val,fun j => (A j).property,fun s hs => ha ⟨s,hs⟩⟩
  · obtain ⟨I,hI,F,hF,hcov⟩ :=
      IU1637.cover_attained (θ := Order.succ κ) (le_refl κ)
    apply (support_cover hk _).mp
    rw [hasSmallCover_iff_family]
    exact ⟨I,fun i => ⟨F i,hF i⟩,hI.le,fun s => hcov s.val s.property⟩

theorem ground_price (hk : ℵ₀ ≤ κ) (h : HypothesisA κ) :
    max (ArrayNumber 2 κ κ (Slot κ)) (IU1637.cover (Order.succ κ) κ κ) = Order.succ κ := by
  have hu := (table_list hk _).mp (ground_one hk h)
  rw [card_ord] at hu
  rw [ground_cover hk, max_eq_right (hu.trans (one_le_aleph0.trans (hk.trans (Order.le_succ κ))))]

theorem add_square (hk : ℵ₀ < κ) (h : HypothesisA κ) :
    WleastTruth (AddRO (Order.succ κ)) 2 κ κ 2 (Order.succ κ) = ⊤ ∧
    WU (⊤ : AddRO (Order.succ κ)) 2 κ κ 2 = Order.succ κ ∧
    ∀ p : AddRO (Order.succ κ), ⊥ < p →
      WU p 2 κ κ 2 = Order.succ κ ∧
      ∀ τ, p ≤ WfamilyTruth (AddRO (Order.succ κ)) 2 κ κ 2 τ ↔ Order.succ κ ≤ τ := by
  have ht := IU1638.cohen hk le_rfl (Order.le_succ κ) h.1 2 le_rfl
  have htop := IU1638.cohen_top hk le_rfl (Order.le_succ κ) h.1 2 le_rfl
  have he := ground_price hk.le h
  rw [he] at ht htop
  refine ⟨ht.2.1,htop.1.trans htop.2,fun p hp => ?_⟩
  refine ⟨(ht.1 p hp).1.trans (ht.1 p hp).2,fun τ => ?_⟩
  have hf := (IU1638.cohen_families hk le_rfl (Order.le_succ κ) h.1 2 le_rfl p hp τ).1
  rwa [he] at hf
end IU1639
