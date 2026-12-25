import Base

open Function

namespace LS

/-- Finite bookkeeping for disjoint supports. An assignment for an existing
key can never change, even if the assigned support is empty. -/
structure Ledger (α β : Type) where
  keys : Finset α
  val : α → Finset β
  apart : Pairwise (Disjoint on val)
  void : ∀ i, i ∉ keys → val i = ∅

namespace Ledger

variable {α β : Type}

def Ext (l r : Ledger α β) : Prop := l.keys ⊆ r.keys ∧ ∀ i ∈ l.keys, r.val i = l.val i

theorem Ext.refl (l : Ledger α β) : l.Ext l := ⟨fun _ h => h, fun _ _ => rfl⟩

theorem Ext.trans {l r s : Ledger α β} (hl : l.Ext r) (hr : r.Ext s) : l.Ext s :=
  ⟨fun _ h => hr.1 (hl.1 h), fun i hi => (hr.2 i (hl.1 hi)).trans (hl.2 i hi)⟩

noncomputable def used (l : Ledger α β) : Finset β := by
  classical
  exact l.keys.biUnion l.val

def empty (α β : Type) : Ledger α β where
  keys := ∅
  val := fun _ => ∅
  apart := by intro i j _; exact disjoint_bot_left
  void := fun _ _ => rfl

theorem used_empty (l : Ledger α β) (h : l.keys = ∅) : l.used = ∅ := by
  classical
  simp [used, h]

theorem extend (l : Ledger α β) (i : α) (hi : i ∉ l.keys) (B : Finset β)
    (h : Disjoint B l.used) :
    ∃ r : Ledger α β, l.Ext r ∧ r.val i = B ∧ i ∈ r.keys ∧
      ∀ j ∈ r.keys, j = i ∨ j ∈ l.keys := by
  classical
  have hd (j : α) : Disjoint B (l.val j) := by
    by_cases hj : j ∈ l.keys
    · apply h.mono_right
      intro b hb
      exact Finset.mem_biUnion.mpr ⟨j, hj, hb⟩
    · rw [l.void j hj]
      exact disjoint_bot_right
  let v := Function.update l.val i B
  have ha : Pairwise (Disjoint on v) := by
    intro j k hjk
    change Disjoint (v j) (v k)
    by_cases hj : j = i
    · subst j
      simpa only [v, update_self, update_of_ne (Ne.symm hjk)] using hd k
    by_cases hk : k = i
    · subst k
      simpa only [v, update_self, update_of_ne hj] using (hd j).symm
    simpa only [v, update_of_ne hj, update_of_ne hk] using (show Disjoint (l.val j) (l.val k) from l.apart hjk)
  have hv (j : α) (hj : j ∉ insert i l.keys) : v j = ∅ := by
    simp only [Finset.mem_insert, not_or] at hj
    exact (update_of_ne hj.1 _ _).trans (l.void j hj.2)
  refine ⟨⟨insert i l.keys, v, ha, hv⟩, ⟨Finset.subset_insert _ _, ?_⟩,
    update_self _ _ _, Finset.mem_insert_self _ _, fun _ h' => Finset.mem_insert.mp h'⟩
  intro j hj
  exact update_of_ne (fun hji : j = i => hi (hji ▸ hj)) _ _

theorem limit (l : ℕ → Ledger α β) (h : ∀ n, (l n).Ext (l (n+1)))
    (hall : ∀ i, ∃ n, i ∈ (l n).keys) :
    ∃ v : α → Finset β, Pairwise (Disjoint on v) ∧
      ∀ n i, i ∈ (l n).keys → v i = (l n).val i := by
  have hmono (m n : ℕ) (hmn : m ≤ n) : (l m).Ext (l n) := by
    induction n, hmn using Nat.le_induction with
    | base => exact Ext.refl _
    | succ n _ ih => exact ih.trans (h n)
  choose stage hs using hall
  let v (i : α) := (l (stage i)).val i
  have stable (n : ℕ) (i : α) (hi : i ∈ (l n).keys) : v i = (l n).val i := by
    rcases le_total (stage i) n with hle | hle
    · exact ((hmono _ _ hle).2 i (hs i)).symm
    · exact (hmono _ _ hle).2 i hi
  refine ⟨v, ?_, stable⟩
  intro i j hij
  change Disjoint (v i) (v j)
  let n := max (stage i) (stage j)
  have hi : i ∈ (l n).keys := (hmono _ _ (le_max_left _ _)).1 (hs i)
  have hj : j ∈ (l n).keys := (hmono _ _ (le_max_right _ _)).1 (hs j)
  rw [stable n i hi, stable n j hj]
  exact (l n).apart hij

end Ledger

end LS
