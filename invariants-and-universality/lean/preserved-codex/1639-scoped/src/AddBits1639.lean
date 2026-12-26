import IU1637Cohen
import Powers1639

/-! §16.3.9. Distinct columns of the actual Cohen forcing give distinct
names for subsets of the checked countable roster. -/
set_option autoImplicit false
set_option warningAsError true

open Cardinal IU.Root.Packing EastonGround EastonBV EastonBV.Name IU1637Cohen
namespace IU1639
universe u

/-- Below every condition there is an extension assigning opposite bits
to the two columns at one common fresh position. -/
theorem add_separation (θ : Cardinal.{u}) :
    ∃ a : Slot θ → NatKey.{u} → PosetRO (AddPoset ℵ₀ θ),
      ∀ i j, i ≠ j → beq (asSet (a i)) (asSet (a j)) = ⊥ := by
  let e : NatKey.{u} ≃ Carrier (ℵ₀ : Cardinal.{u}) :=
    Classical.choice (Cardinal.eq.mp (by simp [NatKey, Carrier]))
  let a (i : Slot θ) (n : NatKey.{u}) : PosetRO (AddPoset ℵ₀ θ) :=
    IU1637Cohen.bit ℵ₀ (i, e n)
  refine ⟨a, ?_⟩
  intro i j hij
  apply bot_unique
  intro p hp
  have he : condition p ≤ beq (asSet (a i)) (asSet (a j)) :=
    (condition_le_iff _ _).mpr hp
  obtain ⟨r, hr⟩ : ∃ r : Carrier (ℵ₀ : Cardinal.{u}), r ∉ Prod.snd '' dom p := by
    by_contra! h
    have hs : (Set.univ : Set (Carrier (ℵ₀ : Cardinal.{u}))) ⊆ Prod.snd '' dom p :=
      fun x _ => h x
    have ht := (mk_le_mk_of_subset hs).trans_lt (mk_image_le.trans_lt p.small)
    rw [mk_univ, mk_ord_toType] at ht
    exact (lt_irrefl _) ht
  have hi : (i, r) ∉ dom p := fun h => hr ⟨(i, r), h, rfl⟩
  let q := put le_rfl p (i, r) hi true
  have hj : (j, r) ∉ dom q := by
    intro h
    obtain ⟨b, hb⟩ := mem_dom.mp h
    rcases Set.mem_insert_iff.mp hb with h' | h'
    · exact hij ((Prod.mk.inj (Prod.mk.inj h').1).1.symm)
    · exact hr ⟨(j, r), mem_dom.mpr ⟨b, h'⟩, rfl⟩
  let t := put le_rfl q (j, r) hj false
  have ht : condition t ≤ condition q := condition_mono (put_le le_rfl q (j, r) hj false)
  have hq : condition q ≤ condition p := condition_mono (put_le le_rfl p (i, r) hi true)
  have h₁ : condition t ≤ a i (e.symm r) := by
    rw [show a i (e.symm r) = IU1637Cohen.bit ℵ₀ (i, r) by simp [a]]
    exact ht.trans (bit_true (put_bit le_rfl p (i, r) hi true))
  have h₀ : condition t ≤ (a j (e.symm r))ᶜ := by
    rw [show a j (e.symm r) = IU1637Cohen.bit ℵ₀ (j, r) by simp [a]]
    exact bit_false (put_bit le_rfl q (j, r) hj false)
  have hb := (le_inf (ht.trans (hq.trans he)) h₁).trans (subset_entry (a i) (a j) (e.symm r))
  exact (IU1637Cohen.positive t (bot_unique ((le_inf hb h₀).trans_eq inf_compl_eq_bot))).elim

end IU1639

#print axioms IU1639.add_separation
