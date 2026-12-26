import BoundedStages1639
import AddStages1639
import AddSize1639

/-! §16.3.9. Simultaneous named decoders along the actual initial Cohen
suborders. The bound for each code also works at all later stages. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal EastonBV EastonBV.Name IU1631 IU.Root.Packing
open IU.Root.Ch17.JointGroups.Boundary
namespace IU1639
universe u
variable {κ : Cardinal.{u}}

theorem add_decoders (hk : ℵ₀ ≤ κ) (h : HypothesisA κ) :
    ∃ L : ∀ i : Stage κ, Name (AddStage i),
      (∀ j, (square κ).coversTruth κ (1 : Cardinal.{u}).ord (L j) = ⊤) ∧
      (∀ j : Stage κ, #(ℕ → IU1632.Index (AddStage j) (Slot κ)) = κ) ∧
      ∀ (p : AddFull κ) (V D M : Name (AddFull κ)), p ≤ sub V (check (roster NatKey.{u})) →
        p ≤ sub D (check (roster (Slot κ))) → p ≤ sub M (check (roster (Triple κ))) →
        ∃ i : Stage κ, ∀ j ≥ i, ∃ (r : NatKey.{u} → AddStage j) (d : Slot κ → AddStage j)
          (m : Triple κ → AddStage j),
          p ≤ beq V (asSet (addStageMap j ∘ r)) ∧ p ≤ beq D (asSet (addStageMap j ∘ d)) ∧
          p ≤ beq M (asSet (addStageMap j ∘ m)) ∧
          addStageMap j (lawsAt κ (asSet r) (asSet d) (asSet m)) = lawsAt κ V D M := by
  let _ : ∀ i : Stage κ, Nontrivial (AddStage i) := stage_nontrivial
  exact bounded_decoders (B := AddFull κ) (S := AddStage (κ := κ)) hk h
    (add_ccc (Order.succ κ)) (addStageMap (κ := κ))
    (addStage_mono κ) (addStage_dense hk) (stage_density hk) (stage_ccc (κ := κ))

end IU1639
#print axioms IU1639.add_decoders
