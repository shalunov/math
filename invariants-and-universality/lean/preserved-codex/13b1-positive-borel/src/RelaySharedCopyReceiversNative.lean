import RelayCopyPositionRankNative
import RelaySeedDiagramBranchNative
import RelayCopiedImageMountNative
import RelayCopiedBranchDescentNative
import RelaySharedSeedBranchNative
import RelayAttemptDichotomyNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B2.Dyadic.StemCode
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V M : ZFCModel.{0}}

theorem actual_same_model_copied_branch_from_seed_successors {L O E J F π Q A U : M.obj}
    (orig : OriginalTreeDiagram M L O J F)
    (forward : ∀ i j, M.atPair O i j → M.mem i j)
    (trans : ∀ i j k, M.atPair O i j → M.atPair O j k → M.atPair O i k)
    (lm : M.Map L M.omega U)
    (em : ∀ i, M.mem i M.omega → ∃ q, M.atPair E i q ∧ M.Map q M.omega (M.app L i))
    (ef : ∀ i a b, M.atPair E i a → M.atPair E i b → a = b)
    (edom : ∀ i a, M.atPair E i a → M.mem i M.omega)
    (bd : ∀ i, M.mem i M.omega → M.sub (M.app L i) A)
    (root : Elementary M (M.app L M.empty) Q π)
    (data : OriginalSeedSuccessors M L O J π Q) :
    SameModelCopiedBranch M L O J E π Q U :=
  actual_shared_branch_map_provider bd
    (actual_shared_copied_branch_from_seed_successors orig forward trans lm em ef edom bd root data)

/-- Direct transfer from any of the same-model producers. The
elementary charts can be new. The descending branch returned by this
theorem belongs to the original model. -/
theorem actual_same_model_copy_descent {L O E J π Q A U : V.obj}
    (e : Inclusion V M)
    (em : ∀ i, V.mem i V.omega → ∃ q, V.atPair E i q ∧ V.Map q V.omega (V.app L i))
    (ef : ∀ i a b, V.atPair E i a → V.atPair E i b → a = b)
    (edom : ∀ i a, V.atPair E i a → V.mem i V.omega)
    (bd : ∀ i, V.mem i V.omega → V.sub (V.app L i) A)
    (copy : SameModelCopiedBranch M (e.j L) (e.j O) (e.j J) (e.j E) (e.j π) (e.j Q) (e.j U)) :
    OriginalAttemptBranch V O E J π Q := by
  obtain ⟨P,C,W,L',J',T,ν,S,w,_⟩ := copy
  obtain ⟨_,_,_,_,_,_,_,sm,b,t,u⟩ := w
  exact actual_copied_branch_descent e em ef edom bd t
    (fun _ _ xx yy => (u _ _ xx yy).mp) sm b

/-- It suffices to verify successor closure on a single internal stock
in the receiving model. -/
theorem actual_original_branch_from_included_stock {L O E J F π Q A U : V.obj}
    (e : Inclusion V M)
    (orig : OriginalTreeDiagram V L O J F)
    (forward : ∀ i j, V.atPair O i j → V.mem i j)
    (trans : ∀ i j k, V.atPair O i j → V.atPair O j k → V.atPair O i k)
    (lm : V.Map L V.omega U)
    (em : ∀ i, V.mem i V.omega → ∃ q, V.atPair E i q ∧ V.Map q V.omega (V.app L i))
    (ef : ∀ i a b, V.atPair E i a → V.atPair E i b → a = b)
    (edom : ∀ i a, V.atPair E i a → V.mem i V.omega)
    (bd : ∀ i, V.mem i V.omega → V.sub (V.app L i) A)
    (root : Elementary V (V.app L V.empty) Q π)
    (live : ∃ D, CopyStock M (e.j L) (e.j O) (e.j J) (e.j π) (e.j Q) D) :
    SameModelCopiedBranch M (e.j L) (e.j O) (e.j J) (e.j E) (e.j π) (e.j Q) (e.j U) ∧
    OriginalAttemptBranch V O E J π Q := by
  obtain ⟨tree,fw,tr,levels',enums,uniq,domain,sub⟩ :=
    actual_inclusion_copy_inputs e orig forward trans lm em ef edom bd
  have base : Elementary M (M.app (e.j L) M.empty) (e.j Q) (e.j π) := by
    rw [← e.zero,lift_app e lm V.laws.infinity.1.1]
    exact actual_inclusion_elementary e root
  have copy := (actual_same_model_copied_branch_iff_stock tree fw tr levels' enums uniq domain sub base).mpr live
  exact ⟨copy,actual_same_model_copy_descent e em ef edom bd copy⟩

/-- The receiving model supplies the seed presentations. All original
attempt-tree inputs are over V, and the new sequence in V can be used
directly with the original limit receiver. -/
theorem actual_original_branch_from_included_seed_successors {L O E J F π Q A U : V.obj}
    (e : Inclusion V M)
    (orig : OriginalTreeDiagram V L O J F)
    (forward : ∀ i j, V.atPair O i j → V.mem i j)
    (trans : ∀ i j k, V.atPair O i j → V.atPair O j k → V.atPair O i k)
    (lm : V.Map L V.omega U)
    (em : ∀ i, V.mem i V.omega → ∃ q, V.atPair E i q ∧ V.Map q V.omega (V.app L i))
    (ef : ∀ i a b, V.atPair E i a → V.atPair E i b → a = b)
    (edom : ∀ i a, V.atPair E i a → V.mem i V.omega)
    (bd : ∀ i, V.mem i V.omega → V.sub (V.app L i) A)
    (root : Elementary V (V.app L V.empty) Q π)
    (data : OriginalSeedSuccessors M (e.j L) (e.j O) (e.j J) (e.j π) (e.j Q)) :
    SameModelCopiedBranch M (e.j L) (e.j O) (e.j J) (e.j E) (e.j π) (e.j Q) (e.j U) ∧
    OriginalAttemptBranch V O E J π Q := by
  obtain ⟨tree,_,_,_,_,_,_,sub⟩ := actual_inclusion_copy_inputs e orig forward trans lm em ef edom bd
  obtain ⟨branch,old⟩ := actual_original_branch_from_included_lifts e orig forward trans lm em ef edom bd root
    (actual_local_copy_lifts_from_seed_successors tree data)
  exact ⟨actual_shared_branch_map_provider sub branch,old⟩

/-- Type-check the handoff to the existing native theorem without changing
its signature or replaying its construction. -/
theorem original_attempt_branch_receiver {L O E J F π Q A U : V.obj}
    (orig : OriginalTreeDiagram V L O J F)
    (forward : ∀ i j, V.atPair O i j → V.mem i j)
    (lm : V.Map L V.omega U)
    (em : ∀ i, V.mem i V.omega → ∃ q, V.atPair E i q ∧ V.Map q V.omega (V.app L i) ∧
      V.Onto q V.omega (V.app L i))
    (ef : ∀ i a b, V.atPair E i a → V.atPair E i b → a = b)
    (bd : ∀ i, V.mem i V.omega → V.sub (V.app L i) A)
    (w : OriginalAttemptBranch V O E J π Q) :
    OriginalGoodAttemptLimit V L O π Q := by
  obtain ⟨R,μ,S,r,m,sm,b⟩ := w
  exact actual_attempt_branch_elementary_limit orig forward r m sm b lm em ef bd

end IU13B2.Dyadic.InternalTree.Loom
