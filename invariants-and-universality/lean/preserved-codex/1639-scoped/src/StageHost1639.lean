import RelativeHost1639

/-! §16.3.9. A ground host on every bounded stage where the named
equation set is available. The host is chosen before the checked guests
and stays in the variety for the full forcing. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open EastonBV EastonBV.Name IU1631
namespace IU1639
universe u
variable {κ : Cardinal.{u}}

theorem stage_ground_host (hk : ℵ₀ ≤ κ) (h : HypothesisA κ) (i : Stage κ)
    (V : ℕ → AddStage i) (p : AddStage i) (hp : ⊥ < p) :
    ∃ q : AddStage i, ⊥ < q ∧ q ≤ p ∧
      ∃ (H : Type u) (_ : Group H) (s : H ↪ Slot κ),
        ClassTwo H ∧ checkedLaws q V s ∧ checkedLaws (addStageMap i q) (addStageMap i ∘ V) s ∧
        ∀ r : AddStage i, ⊥ < r → r ≤ q →
          ∀ (G : Type u) [Group G] (g : G ↪ Slot κ), ClassTwo G → checkedLaws r V g →
            ∃ f : G →* H, Function.Injective f := by
  let : Nontrivial (AddStage i) := stage_nontrivial i
  obtain ⟨ht,L,hL⟩ := stage_decoder (B := AddStage i) hk h (stage_density hk i) (stage_ccc i)
  have hA := (table_list hk _).mp ((ht.systems (square κ)).descend _ p hp L (le_top.trans hL.ge))
  rw [card_ord] at hA
  obtain ⟨q,hq,hqp,H,inst,s,hclass,hm,hcov⟩ :=
    ground_named_host hk (single hk h.1 hA) V p hp
  exact ⟨q,hq,hqp,H,inst,s,hclass,hm,checked_up q V s hm (addStageMap i),hcov⟩

theorem eventually_ground_hosts (hk : ℵ₀ ≤ κ) (h : HypothesisA κ)
    (V : Name (AddFull κ)) :
    ∃ i : Stage κ, ∀ j ≥ i, ∃ W : ℕ → AddStage j,
      addStageMap j ∘ W = (fun n => coeff NatKey.{u} V ⟨n⟩) ∧
      ∀ p : AddStage j, ⊥ < p →
        ∃ q : AddStage j, ⊥ < q ∧ q ≤ p ∧
          ∃ (H : Type u) (_ : Group H) (s : H ↪ Slot κ),
            ClassTwo H ∧ checkedLaws q W s ∧
            addStageMap j q ≤ lawsAt κ V (asSet (bit (AddFull κ) ∘ (guestCode s).1))
              (asSet (bit (AddFull κ) ∘ (guestCode s).2)) ∧
            ∀ r : AddStage j, ⊥ < r → r ≤ q →
              ∀ (G : Type u) [Group G] (g : G ↪ Slot κ), ClassTwo G → checkedLaws r W g →
                ∃ f : G →* H, Function.Injective f := by
  have hx : #(NatKey.{u}) ≤ κ := by simpa [NatKey] using hk
  obtain ⟨i,hi⟩ := stage_values (B := AddFull κ) (S := AddStage (κ := κ))
    hk (add_ccc (Order.succ κ)) (addStageMap (κ := κ)) (addStage_mono κ)
    (addStage_dense hk) hx (coeff NatKey.{u} V)
  refine ⟨i,fun j hj => ?_⟩
  obtain ⟨W,hW⟩ := hi j hj
  have he : addStageMap j ∘ (fun n => W ⟨n⟩) = (fun n => coeff NatKey.{u} V ⟨n⟩) :=
    funext fun n => congrFun hW ⟨n⟩
  refine ⟨fun n => W ⟨n⟩,he,fun p hp => ?_⟩
  obtain ⟨q,hq,hqp,H,inst,s,hclass,hm,hu,hcov⟩ := stage_ground_host hk h j (fun n => W ⟨n⟩) p hp
  refine ⟨q,hq,hqp,H,inst,s,hclass,hm,?_,hcov⟩
  rw [he,checkedLaws,lawsAt,asSet_read] at hu
  exact hu
end IU1639
