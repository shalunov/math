import Supports1638
import Supports1639

/-! §16.3.9. Chain condition and density for the Cohen completion and
the complete suborders retaining the initial segments of κ⁺ columns. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open Cardinal EastonGround IU1631 IU1637Cohen
namespace IU1639
universe u
variable {P : Type u} [Preorder P] {θ κ : Cardinal.{u}}

theorem completion_nontrivial (p : P) : Nontrivial (PosetRO P) :=
  ⟨⟨condition p, ⊥, fun h => roSet_bot p ((condition_le_iff _ _).mp h.le)⟩⟩

theorem completion_ccc
    (hc : DeltaCount.ChainCondition (Order.succ ℵ₀) (@SparseNames.Compatible P _)) :
    CCC (PosetRO P) :=
  fun A hA => le_aleph0_iff_set_countable.mp
    (Order.lt_succ_iff.mp (ro_cc hc A hA.1 hA.2))

/-- Use the principal regular opens as the dense family. -/
theorem completion_density (h : #P ≤ κ) : DensityLE (PosetRO P) κ := by
  refine ⟨Set.range condition, mk_range_le.trans h, ?_⟩
  intro b hb
  have hne : ∃ p, p ∈ roSet b := by
    by_contra! hn
    exact hb (bot_unique (fun p hp => (hn p hp).elim))
  obtain ⟨p, hp⟩ := hne
  exact ⟨condition p, ⟨p, rfl⟩, fun he => roSet_bot p ((condition_le_iff _ _).mp he.le),
    (condition_le_iff _ _).mpr hp⟩

theorem add_nontrivial (θ : Cardinal.{u}) : Nontrivial (PosetRO (AddPoset ℵ₀ θ)) :=
  completion_nontrivial (blank le_rfl)

theorem add_ccc (θ : Cardinal.{u}) : CCC (PosetRO (AddPoset ℵ₀ θ)) :=
  completion_ccc (chainCondition isRegular_aleph0 (powerlt_aleph0 le_rfl).le)

/-- Regard every condition as retained on the entire set of coordinates. -/
theorem add_size (hθ : ℵ₀ ≤ θ) : #(AddPoset ℵ₀ θ) ≤ θ := by
  let T : Set (Carrier θ × Carrier ℵ₀) := Set.univ
  have hT : #T ≤ θ := by
    rw [show T = Set.univ from rfl, mk_univ, mk_prod, lift_id, lift_id,
      show #(Carrier θ) = θ from mk_ord_toType θ,
      show #(Carrier ℵ₀) = ℵ₀ from mk_ord_toType _]
    exact (mul_le_mul' le_rfl hθ).trans_eq (mul_eq_self hθ)
  let f : AddPoset ℵ₀ θ → Retained ℵ₀ T := fun p => ⟨p, Set.subset_univ _⟩
  have hf : Function.Injective f := fun _ _ he => congrArg Subtype.val he
  exact (mk_le_of_injective hf).trans (IU1638.retained_coords_le hθ hT)

theorem add_density (hθ : ℵ₀ ≤ θ) : DensityLE (PosetRO (AddPoset ℵ₀ θ)) θ :=
  completion_density (add_size hθ)

theorem stage_nontrivial (i : Carrier (Order.succ κ)) :
    Nontrivial (PosetRO (Retained ℵ₀
      {x : Carrier (Order.succ κ) × Carrier ℵ₀ | x.1 < i})) :=
  completion_nontrivial (project _ (blank le_rfl))

theorem stage_ccc (i : Carrier (Order.succ κ)) :
    CCC (PosetRO (Retained ℵ₀
      {x : Carrier (Order.succ κ) × Carrier ℵ₀ | x.1 < i})) :=
  completion_ccc (IU1638.retained_cc _)

/-- A stage has at most κ columns and retains every bit on those columns.
This includes the empty initial segment. -/
theorem stage_size (hk : ℵ₀ ≤ κ) (i : Carrier (Order.succ κ)) :
    #(Retained ℵ₀ {x : Carrier (Order.succ κ) × Carrier ℵ₀ | x.1 < i}) ≤ κ := by
  apply IU1638.retained_coords_le hk
  have hsub : {x : Carrier (Order.succ κ) × Carrier ℵ₀ | x.1 < i} ⊆
      Set.Iio i ×ˢ (Set.univ : Set (Carrier ℵ₀)) :=
    fun _ h => ⟨h, Set.mem_univ _⟩
  refine (mk_le_mk_of_subset hsub).trans ?_
  rw [mk_setProd, mk_univ, show #(Carrier ℵ₀) = ℵ₀ from mk_ord_toType _]
  exact (mul_le_mul' (initial_size i) hk).trans_eq (mul_eq_self hk)

theorem stage_density (hk : ℵ₀ ≤ κ) (i : Carrier (Order.succ κ)) :
    DensityLE (PosetRO (Retained ℵ₀
      {x : Carrier (Order.succ κ) × Carrier ℵ₀ | x.1 < i})) κ :=
  completion_density (stage_size hk i)

end IU1639
#print axioms IU1639.add_nontrivial
#print axioms IU1639.add_ccc
#print axioms IU1639.add_size
#print axioms IU1639.add_density
#print axioms IU1639.stage_nontrivial
#print axioms IU1639.stage_ccc
#print axioms IU1639.stage_size
#print axioms IU1639.stage_density
