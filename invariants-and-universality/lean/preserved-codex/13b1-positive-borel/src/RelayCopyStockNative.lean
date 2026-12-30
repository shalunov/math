import RelaySameModelCopiedBranchNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

/-- The graph D contains just the pairs (stage, chart) used by the
branch. There is no condition on other elementary charts. -/
theorem actual_copy_stock_of_branch {L O J E F π Q U : M.obj}
    (orig : OriginalTreeDiagram M L O J F)
    (h : SameModelCopiedBranch M L O J E π Q U) :
    ∃ D, CopyStock M L O J π Q D := by
  obtain ⟨P,C,V,L',J',R,μ,S,w,c0,_⟩ := h
  obtain ⟨pm,p0,legal,cm,ce,_,sq,_⟩ := w
  obtain ⟨D,r⟩ := M.relate M.omega V (push P (M.env C))
    (fun s => ∃ k, M.atPair (s 2) k (s 0) ∧ M.atPair (s 3) k (s 1)) (by sets16410)
  change M.Rel M.omega V D (fun i c => ∃ k, M.atPair P k i ∧ M.atPair C k c) at r
  have hit k (kw : M.mem k M.omega) : M.atPair D (M.app P k) (M.app C k) :=
    (r.2 _ _ (pm.2 _ kw).1 (cm.2 _ kw).1).mpr ⟨k,(pm.2 _ kw).2,(cm.2 _ kw).2⟩
  refine ⟨D,?_,?_⟩
  · rw [← c0]
    have z := hit _ M.laws.infinity.1.1
    rwa [p0] at z
  intro i c ic _
  obtain ⟨i',c',iw,cv,eq⟩ := r.1 _ ic
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
  obtain ⟨k,ki,kc⟩ := (r.2 _ _ iw cv).mp ic
  rw [← map_at pm ki,← map_at cm kc]
  have kw := (pair_domain pm ki).1
  have sw := M.laws.infinity.1.2 _ kw
  have ij := legal _ _ sw (at_top _ _)
  obtain ⟨f,ff⟩ := orig.arrow _ _ (pm.2 _ kw).1 (pm.2 _ sw).1 (.inr ij)
  exact ⟨_,_,f,hit _ sw,(pm.2 _ sw).1,ij,ff,ce _ sw,fun _ xx => sq _ kw _ _ ff xx⟩

/-- Exact criterion. An internal set of viable positions suffices and
can be recovered from any solution. In particular, the play need not
advance from every root-compatible elementary embedding. -/
theorem actual_same_model_copied_branch_iff_stock {L O E J F π Q A U : M.obj}
    (orig : OriginalTreeDiagram M L O J F)
    (forward : ∀ i j, M.atPair O i j → M.mem i j)
    (trans : ∀ i j k, M.atPair O i j → M.atPair O j k → M.atPair O i k)
    (lm : M.Map L M.omega U)
    (em : ∀ i, M.mem i M.omega → ∃ q, M.atPair E i q ∧ M.Map q M.omega (M.app L i))
    (ef : ∀ i a b, M.atPair E i a → M.atPair E i b → a = b)
    (edom : ∀ i a, M.atPair E i a → M.mem i M.omega)
    (bd : ∀ i, M.mem i M.omega → M.sub (M.app L i) A)
    (root : Elementary M (M.app L M.empty) Q π) :
    SameModelCopiedBranch M L O J E π Q U ↔ ∃ D, CopyStock M L O J π Q D := by
  refine ⟨actual_copy_stock_of_branch orig,?_⟩
  rintro ⟨D,live⟩
  obtain ⟨P,C,V,pm,base,legal,cm,ce,c0,sq⟩ :=
    actual_elementary_copy_path_on_stock orig lm bd trans root live
  exact actual_shared_branch_map_provider bd
    (actual_shared_copied_branch_from_path orig forward lm em ef edom bd root
      pm base legal cm ce c0 sq)

end IU13B2.Dyadic.InternalTree.Loom
