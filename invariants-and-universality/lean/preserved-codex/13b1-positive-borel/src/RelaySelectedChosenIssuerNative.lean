import RelaySelectedUniquenessNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}
open IU13B1.Large.Emb.BisimTest

/-- Mount the issuer already chosen by a strength instance. It suffices
that its target contains the support cutoff and its critical image
contains the support bound. -/
theorem actual_selected_chosen_issuer {δ W H κ ℓ A b θ R Y j : M.obj}
    (h : Inaccessible M δ) (v : levels M δ W) (kδ : M.mem κ δ)
    (ωκ : M.mem M.omega κ) (kell : M.mem κ ℓ) (ellδ : M.mem ℓ δ)
    (θo : M.Ordinal θ) (δθ : M.mem δ θ)
    (r : levels M θ R) (ty : M.isTrans Y) (el : Elementary M (M.app R θ) Y j)
    (fixed : ∀ b, M.mem b κ → M.app j b = b)
    (jump : M.mem (supportCutoff ℓ) (M.app j κ))
    (inside : M.sub (M.app R (supportCutoff ℓ)) Y)
    (agree : ∀ x, M.mem x (M.app R (supportCutoff ℓ)) → (M.mem x H ↔ M.mem x (M.app j H)))
    (ax : M.mem A (M.app W δ)) (tr : M.isTrans A) (a0 : M.mem b A) :
    ∃ I O N D P F L J Q S T C B f,
      SelectedOriginal M (M.app W δ) H κ ℓ θ A R Y j I O N D P F L J Q S T C B f := by
  obtain ⟨G,Z,gm,stock,rg,powers⟩ := all_finite_support_stocks h v kδ
  have tx := r.trans θo (at_top _ _)
  have inc : M.sub (M.app W δ) (M.app R θ) := by
    rw [← r.agree v θo (below_top δθ) (at_top _ _)]
    exact r.mono θo (at_top _ _) δθ
  obtain ⟨B₀,T₀,tab⟩ := same_embedding_seed_family el tx (fun d dz => inc _ (powers d dz))
  have kx := inc _ (v.ordinals h.1.1 (at_top _ _) _ kδ)
  have ko := ord_mem h.1.1 kδ
  have jo := el.map_ordinal ty kx ko
  have cutoff : M.mem (supportCutoff ℓ) δ :=
    inaccessible_no_last_rank h _ (inaccessible_no_last_rank h _ (inaccessible_no_last_rank h _ ellδ))
  have below : M.mem ℓ (supportCutoff ℓ) :=
    (M.mem_succ _ _).mpr (.inl ((M.mem_succ _ _).mpr (.inl (at_top _ _))))
  have sub : M.sub ℓ (M.app j κ) := jo.1 _ (jo.1 _ jump _ below)
  have seed n z (nw : M.mem n M.omega) (zm : M.Map z n ℓ) :
      M.mem z Y ∧ M.mem z (M.app j (M.app G n)) ∧
      SeedSection M j (M.app G n) z (M.app T₀ (M.ordered (M.app G n) z)) := by
    have nk := ko.1 _ ωκ _ nw
    have nl : M.sub n ℓ := fun _ un => (ord_mem h.1.1 ellδ).1 _ kell _ (ko.1 _ nk _ un)
    have zy := inside _ (tuple_in_support_cutoff r θo (below_top (θo.1 _ δθ _ cutoff)) nl zm)
    have nx := inc _ (v.ordinals h.1.1 (at_top _ _) _ (h.1.1.1 _ kδ _ nk))
    have img : M.Map z (M.app j n) (M.app j κ) := by
      rw [fixed _ nk]
      exact ⟨zm.1,fun _ ii => ⟨sub _ (zm.2 _ ii).1,(zm.2 _ ii).2⟩⟩
    have zj := (elementary_full_function_space el tx ty nx kx (inc _ (gm.2 _ nw).1)
      (fun g => (stock _ nw g).trans supportMap_iff) _ zy).mpr img
    exact ⟨zy,zj,tab.2.2 _ _ ((rg _).mpr ⟨_,nw,rfl⟩) zy zj⟩
  obtain ⟨I,O,N,D,P,F,seeds,sec⟩ := actual_selected_table_seeds h v kδ ωκ θo δθ
    r ty el gm stock rg powers kx fixed tab seed
  obtain ⟨L,J,Q,S,T,C,B,f,orig⟩ := actual_selected_original_of_seeds
    h v kδ ωκ ellδ θo δθ ax tr a0 r ty el fixed agree seeds sec
  exact ⟨I,O,N,D,P,F,L,J,Q,S,T,C,B,f,orig⟩

end IU13B2.Dyadic.InternalTree.Loom.RankSets
