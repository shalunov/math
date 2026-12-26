import MBV.Slots1772

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1100000
noncomputable section
universe u

namespace MixedBV
open EastonGround

/-- Mix dense local embeddings under a fixed decision. Extend the guest by
the host outside the decision, use the existing antichain mixing theorem
with the identity there, then restrict the resulting map back to p. -/
theorem map_on_dense {P W : Type u} [Preorder P]
    {G H : BooleanSimpleGraph (PosetRO P) W} {p : P}
    (h : ∀ q ≤ p, ∃ r ≤ q, ∃ f, MapAt (condition r) G H f) :
    ∃ f, MapAt (condition p) G H f := by
  classical
  let A : BooleanSimpleGraph (PosetRO P) W :=
    ⟨fun x y => (condition p ⊓ G.bit x y) ⊔ ((condition p)ᶜ ⊓ H.bit x y),
      fun x y => by rw [G.symm x y,H.symm x y],
      fun x => by simp [G.loopless,H.loopless]⟩
  have inside (x y : W) : condition p ⊓ A.bit x y = condition p ⊓ G.bit x y := by
    simp [A,inf_sup_left,← inf_assoc]
  have dense (q : P) : ∃ r ≤ q, ∃ f, MapAt (condition r) A H f := by
    by_cases hc : SparseNames.Compatible q p
    · obtain ⟨s,hs,hsp⟩ := hc
      obtain ⟨r,hr,f,hf⟩ := h s hsp
      refine ⟨r,hr.trans hs,f,hf.restrict_guest le_rfl ?_⟩
      intro x y
      simpa only [← inf_assoc,inf_eq_left.2 (condition_mono (hr.trans hsp))] using
        congrArg (condition r ⊓ ·) (inside x y).symm
    · have hd := condition_disjoint_of_incompatible hc
      let e (x i : W) : PosetRO P := if x = i then ⊤ else ⊥
      have idH : MapAt (condition q) H H e := by
        refine ⟨fun x => le_iSup_of_le x (by simp [e]),?_,?_,?_⟩
        · intro x i j ne
          rcases eq_or_ne x i with rfl|hn
          · simp [e,ne]
          · simp [e,hn]
        · intro x y i ne
          rcases eq_or_ne x i with rfl|hn
          · simp [e,Ne.symm ne]
          · simp [e,hn]
        · intro x y i j
          rcases eq_or_ne x i with rfl|hn
          · rcases eq_or_ne y j with rfl|hm
            · rfl
            · simp [e,hm]
          · simp [e,hn]
      refine ⟨q,le_rfl,e,idH.restrict_guest le_rfl ?_⟩
      intro x y
      simp only [A,inf_sup_left,← inf_assoc,disjoint_iff.1 hd,bot_inf_eq,bot_sup_eq,
        inf_eq_left.2 (le_compl_iff_disjoint_right.2 hd)]
  obtain ⟨f,hf⟩ := GlobalCover.join_maps A H dense
  exact ⟨f,hf.restrict_guest le_top inside⟩

#print axioms map_on_dense
end MixedBV
end
