import MBV.TailRead

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {P : Type u} [Preorder P] {ρ k : Cardinal.{u}}

/-- The Boolean pieces of first occurrence partition the full value.
Continuity rules out first occurrence at any limit above the starting cut. -/
theorem first_entry (hr : ρ.IsSingular) (hi : ℵ₀ ≤ k) (hk : k < ρ) (hs : ∃ a, k = succ a)
    (X : Cardinal.{u} → PosetRO P) (full : X ρ = ⊤)
    (lim : ∀ r, k < r → r ≤ ρ → (∀ a < r, succ a < r) →
      X r = ⨆ s : {s : Cardinal.{u} // k ≤ s ∧ s < r}, X s.val) :
    ∃ tag : CardTail ρ k true → PosetRO P, (⨆ i, tag i) = ⊤ ∧
      (∀ i, tag i ≤ X (entry i)) ∧
      (∀ i r, k ≤ r → r < entry i → Disjoint (tag i) (X r)) ∧
      (∀ i j, i ≠ j → Disjoint (tag i) (tag j)) := by
  let prior (r : Cardinal.{u}) := ⨆ s : {s : Cardinal.{u} // k ≤ s ∧ s < r}, X s.val
  let tag (i : CardTail ρ k true) := X (entry i) ⊓ (prior (entry i))ᶜ
  have below (i : CardTail ρ k true) : tag i ≤ X (entry i) := inf_le_left
  have first (i : CardTail ρ k true) (r : Cardinal.{u}) (h : k ≤ r) (lt : r < entry i) :
      Disjoint (tag i) (X r) := by
    have le : X r ≤ prior (entry i) := le_iSup
      (fun s : {s : Cardinal.{u} // k ≤ s ∧ s < entry i} => X s.val) ⟨r,h,lt⟩
    exact (disjoint_compl_left : Disjoint (prior (entry i))ᶜ (prior (entry i))).mono inf_le_right le
  refine ⟨tag,?_,below,first,?_⟩
  · have cover (r : Cardinal.{u}) : k ≤ r → r ≤ ρ → X r ≤ ⨆ i, tag i := by
      refine wellFounded_lt.induction (C := fun r => k ≤ r → r ≤ ρ → X r ≤ ⨆ i, tag i) r ?_
      intro b ih hkb hb
      have earlier : prior b ≤ ⨆ i, tag i :=
        iSup_le fun s => ih s.val s.property.2 s.property.1 (s.property.2.le.trans hb)
      by_cases suc : ∃ a, b = succ a
      · have small : b < ρ := by
          obtain ⟨a,ha⟩ := suc
          exact ha.trans_lt (hr.isSuccLimit.succ_lt ((lt_succ a).trans_le (ha.ge.trans hb)))
        obtain ⟨i,he⟩ := tail_hit (s := true) (hi.trans hkb) hkb small (fun _ => suc)
        have newPiece : X b ⊓ (prior b)ᶜ ≤ ⨆ j, tag j := by
          rw [← he]
          exact le_iSup tag i
        exact (sup_inf_inf_compl : X b ⊓ prior b ⊔ X b ⊓ (prior b)ᶜ = X b).ge.trans
          (sup_le (inf_le_right.trans earlier) newPiece)
      · have lt : k < b := hkb.lt_of_ne (fun e => suc (e ▸ hs))
        exact (lim b lt hb (fun a ha => (succ_le_of_lt ha).lt_of_ne
          (fun e => suc ⟨a,e.symm⟩))).le.trans earlier
    exact top_unique (full.ge.trans (cover ρ hk.le le_rfl))
  · intro i j ne
    rcases lt_trichotomy (entry i) (entry j) with h | h | h
    · exact (first j _ i.property.1 h).symm.mono_left (below i)
    · exact (ne (Subtype.ext (Ordinal.ToType.mk.symm.injective
        (Subtype.ext (Cardinal.aleph.injective h))))).elim
    · exact (first i _ j.property.1 h).mono_right (below j)

#check first_entry
#print axioms first_entry
end MixedBV
end
