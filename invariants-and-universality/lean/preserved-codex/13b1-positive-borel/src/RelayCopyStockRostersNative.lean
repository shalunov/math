import RelayCopyStockNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

/-- Construct the stock from a family of elementary charts. Only one
commuting arrow per position is needed, even on a branching tree. -/
theorem actual_copy_stock_from_roster {L O J Q I C V : M.obj}
    (start : M.mem M.empty I)
    (sub : M.sub I M.omega)
    (cm : M.Map C I V)
    (ce : ∀ i, M.mem i I → Elementary M (M.app L i) Q (M.app C i))
    (step : ∀ i, M.mem i I → ∃ j f, M.mem j I ∧ M.atPair O i j ∧ StageArrow M J i j f ∧
      ∀ x, M.mem x (M.app L i) → M.app (M.app C j) (M.app f x) = M.app (M.app C i) x) :
    CopyStock M L O J (M.app C M.empty) Q C := by
  refine ⟨(cm.2 _ start).2,?_⟩
  intro i c ic _
  obtain ⟨j,f,ji,ij,ff,sq⟩ := step _ (pair_domain cm ic).1
  rw [← map_at cm ic]
  exact ⟨j,_,f,(cm.2 _ ji).2,sub _ ji,ij,ff,ce _ ji,sq⟩

/-- The root is computed by the roster. No prescribed root chart or
choice of a path through I is required. -/
theorem actual_same_model_copied_branch_from_roster {L O E J F Q A U I C V : M.obj}
    (orig : OriginalTreeDiagram M L O J F)
    (forward : ∀ i j, M.atPair O i j → M.mem i j)
    (trans : ∀ i j k, M.atPair O i j → M.atPair O j k → M.atPair O i k)
    (lm : M.Map L M.omega U)
    (em : ∀ i, M.mem i M.omega → ∃ q, M.atPair E i q ∧ M.Map q M.omega (M.app L i))
    (ef : ∀ i a b, M.atPair E i a → M.atPair E i b → a = b)
    (edom : ∀ i a, M.atPair E i a → M.mem i M.omega)
    (bd : ∀ i, M.mem i M.omega → M.sub (M.app L i) A)
    (start : M.mem M.empty I)
    (sub : M.sub I M.omega)
    (cm : M.Map C I V)
    (ce : ∀ i, M.mem i I → Elementary M (M.app L i) Q (M.app C i))
    (step : ∀ i, M.mem i I → ∃ j f, M.mem j I ∧ M.atPair O i j ∧ StageArrow M J i j f ∧
      ∀ x, M.mem x (M.app L i) → M.app (M.app C j) (M.app f x) = M.app (M.app C i) x) :
    SameModelCopiedBranch M L O J E (M.app C M.empty) Q U :=
  (actual_same_model_copied_branch_iff_stock orig forward trans lm em ef edom bd (ce _ start)).mpr
    ⟨C,actual_copy_stock_from_roster start sub cm ce step⟩

end IU13B2.Dyadic.InternalTree.Loom
