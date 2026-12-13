module

public import Minkowski50.PackNormal
public import Minkowski50.Torus

@[expose] public section

open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Inhomogeneous.Frame
open scoped Classical
variable {n r s t : ℕ}
variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
set_option linter.unusedSectionVars false

open Real

variable {A : Mat n}

def flat (F : Finset (Fin n)) : Submodule ℝ (Euc n) where
  carrier := {x | ∀ i ∉ F, ∀ j ∉ F, x i = x j}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i hi j hj
    simp [hx i hi j hj,hy i hi j hj]
  smul_mem' := by
    intro c x hx i hi j hj
    simp [hx i hi j hj]

lemma normal_flat (F : Finset (Fin n)) : normal F ∈ flat F := by
  intro i hi j hj
  simp [normal,hi,hj]

lemma flat_step {G F : Finset (Fin n)} (hs : G ⊆ F) (hc : G.card < F.card)
    (hf : F.card < n) {W : Submodule ℝ (Euc n)} (hn : normal F ∈ W) :
    W ⊓ flat G < W ⊓ flat F := by
  obtain ⟨i,hi,hg⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show F.card < (Finset.univ : Finset (Fin n)).card by simpa using hf)
  refine lt_of_le_not_ge (inf_le_inf_left W (show flat G ≤ flat F from
    fun x hx a ha b hb => hx a (mt (@hs a) ha) b (mt (@hs b) hb))) ?_
  intro hl
  have h : normal F ∈ flat G :=
    (show normal F ∈ W ⊓ flat G from hl ⟨hn,normal_flat _⟩).2
  have he := h i hg j (mt (@hs j) hj)
  simp [normal,hi,hj] at he

lemma ranks_below (hn : 0 < n) (ha : |A.det| = 1) (x : Euc n) (s : Finset (Mark A))
    (hs : ∀ v ∈ s, x ∈ cut v) (W : Submodule ℝ (Euc n))
    (hw : ∀ v ∈ s, ∀ h, okMinor v h → normal (rows h) ∈ W) (F : Finset (Fin n))
    (hf : ∀ v ∈ s, ∃ h, okMinor v h ∧ rows h ⊆ F) :
    ∃ G ⊆ F, (G = ∅ ∨ ∃ v ∈ s, G.card = (rep v).k) ∧
      s.card ≤ Module.finrank ℝ (W ⊓ flat G : Submodule ℝ (Euc n)) := by
  have hd : A.det ≠ 0 := by intro he; simp [he] at ha
  induction s using Finset.strongInductionOn generalizing F with
  | _ s ih =>
    rcases Finset.eq_empty_or_nonempty s with he|hne
    · subst s
      exact ⟨∅,Finset.empty_subset _,Or.inl rfl,by simp⟩
    obtain ⟨v,hv,hmax⟩ := Finset.exists_max_image s (fun v => (rep v).k) hne
    obtain ⟨h,hh,hf'⟩ := hf v hv
    have hr := rows_card (minor_injective hh)
    have hl := rank_flag hn ha (hs v hv)
    have he := ih (s.erase v) (Finset.erase_ssubset hv)
      (fun u hu => hs u (Finset.mem_of_mem_erase hu))
      (fun u hu => hw u (Finset.mem_of_mem_erase hu)) (rows h)
    have sup : ∀ u ∈ s.erase v, ∃ g, okMinor u g ∧ rows g ⊆ rows h := by
      intro u hu
      have hu' := Finset.mem_of_mem_erase hu
      have hc := (cmp_flag hn hd (hs v hv) (hs u hu') (hmax u hu')).1
      obtain ⟨g,hg,hg'⟩ := hc.pull_minor (((full_sq _).mpr hd).mul (rep u).full) hh
      refine ⟨g,hg,?_⟩
      intro i hi
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨k,hk⟩ := hg' ⟨j,rfl⟩
      exact Finset.mem_image.mpr ⟨k,mem_univ _,hk⟩
    obtain ⟨G,hG,heG,hbound⟩ := he sup
    have hc : G.card < (rows h).card := by
      rw [hr]
      rcases heG with hG0|⟨u,hu,hu'⟩
      · simp [hG0,hl.1]
      · obtain ⟨hne,hu''⟩ := Finset.mem_erase.mp hu
        rw [hu']
        exact (hmax u hu'').lt_of_ne (mt (cmp_flag hn hd (hs v hv)
          (hs u hu'') (hmax u hu'')).2 hne)
    have hlt := Submodule.finrank_lt_finrank_of_lt
      (flat_step hG hc (hr.trans_lt hl.2) (hw v hv h hh))
    exact ⟨rows h,hf',.inr ⟨v,hv,hr⟩,by
      rw [← Finset.card_erase_add_one hv]
      exact Nat.succ_le_of_lt (hbound.trans_lt hlt)⟩

end Inhomogeneous.Frame
end
