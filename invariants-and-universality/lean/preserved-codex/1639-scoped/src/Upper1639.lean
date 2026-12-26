import Decoders1639
import Mixed1639

/-! §16.3.9. The middle upper bound, in the final cardinal arithmetic.
The single host obtained from the mixed-size tensor construction has
size at most κ⁺. Its bounded pieces are each in the given variety. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
namespace IU1639
universe u
variable {κ δ : Cardinal.{u}} {E : Equations}

/-- Only the larger cardinal needs to absorb countable sequences. -/
theorem one_tensor (hk : ℵ₀ ≤ κ) (h : κ ≤ δ) (hp : δ ^ ℵ₀ = δ)
    (hA : ArrayCover 2 κ δ (Slot κ) 1) (n : ℕ) :
    ∃ H : BoundedTensorCode δ n, ∀ A : BoundedTensorCode κ n, BoundedTensorReceives A H := by
  have hw : WeakArrayNumber 2 κ δ ≤ 1 :=
    csInf_le (OrderBot.bddBelow _) (fixed_array_to_weak h hA)
  have ht : MultiTensorNumber 2 κ δ ≤ 1 :=
    (multiTensor_weak_eq (by decide : 0 < 2) hk h hp).trans_le hw
  obtain ⟨S,hS,hcov⟩ := bounded_rect_cover_of_integral n (integralRect_cover_min hk h)
  have hs := mk_le_one_iff_set_subsingleton.mp (hS.trans ht)
  let U := killedBy (SmallDivisible κ) n
  have hkilled (x : U) : n • x = 0 := Subtype.ext (mem_killedBy.mp x.property)
  have hu : #U ≤ κ := (mk_subtype_le _).trans_eq (smallDivisible_card hk)
  let A := normalTensor hkilled hkilled hkilled hu hu hu (0 : U →+ U →+ U)
  obtain ⟨H,hH,_⟩ := hcov A
  refine ⟨H,fun T => ?_⟩
  obtain ⟨Y,hY,hTY⟩ := hcov T
  exact (hs hY hH) ▸ hTY

theorem middle_chain (hk : ℵ₀ ≤ κ) (hc : (2 : Cardinal.{u}) ^ ℵ₀ = Order.succ κ)
    (hu : ArrayNumber 2 κ κ Bitslot.{u} ≤ Order.succ κ) (hl : GroupLaw.{u} E) :
    ∃ (H : Type u) (_ : Group H), #H ≤ Order.succ κ ∧ GroupModels E H ∧
      ∃ F : Slot (Order.succ κ) → Subgroup H,
        Monotone F ∧ (∀ i, #(F i) ≤ κ) ∧ (∀ i, GroupModels E (F i)) ∧
        ∀ (G : Type u) [Group G], #G ≤ κ → GroupModels E G →
          ∃ i, ∀ j ≥ i, ∃ f : G →* F j, Function.Injective f := by
  have h := Order.le_succ κ
  obtain ⟨T,hT⟩ := one_tensor hk h (theta_power le_rfl hc) (enlarged_packing hk h hc hu)
    (GroupLaws.n E)
  obtain ⟨H,inst,hH,hm,hr⟩ := mixed_host hk h hl T hT
  exact ⟨H,inst,hH,hm,cut hk hH hm hr⟩

end IU1639
