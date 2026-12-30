import RelayAlignedPlayNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B2.Dyadic.StemCode IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {V M : ZFCModel.{0}}

/-- New enumerations in the receiving model suffice for the branch.
They need not be present in the rank in which the issuer was chosen. -/
theorem actual_aligned_receiving_branch {L O J F U A I : V.obj} {π Q E : M.obj}
    (e : Inclusion V M) (orig : OriginalTreeDiagram V L O J F)
    (forward : ∀ i j, V.atPair O i j → V.mem i j)
    (trans : ∀ i j k, V.atPair O i j → V.atPair O j k → V.atPair O i k)
    (lm : V.Map L V.omega U) (bd : ∀ i, V.mem i V.omega → V.sub (V.app L i) A)
    (root : Elementary M (e.j (V.app L V.empty)) Q π)
    (start : V.mem V.empty I) (sub : V.sub I V.omega)
    (play : NominalOldPlay e L O J I π Q)
    (em : ∀ i, M.mem i M.omega → ∃ q, M.atPair E i q ∧ M.Map q M.omega (M.app (e.j L) i))
    (ef : ∀ i a b, M.atPair E i a → M.atPair E i b → a = b)
    (edom : ∀ i a, M.atPair E i a → M.mem i M.omega) :
    SameModelCopiedBranch M (e.j L) (e.j O) (e.j J) E π Q (e.j U) := by
  have tree := actual_inclusion_original_tree e orig lm trans
  have fw i j (ij : M.atPair (e.j O) i j) : M.mem i j := by
    obtain ⟨a,b,rfl,rfl,ab⟩ := actual_inclusion_graph_entry e ij
    exact (e.mem _ _).mpr (forward _ _ ab)
  have tr i j k (ij : M.atPair (e.j O) i j) (jk : M.atPair (e.j O) j k) : M.atPair (e.j O) i k := by
    obtain ⟨a,b,rfl,rfl,ab⟩ := actual_inclusion_graph_entry e ij
    obtain ⟨b',c,be,rfl,bc⟩ := actual_inclusion_graph_entry e jk
    obtain rfl := e.inj _ _ be
    exact (e.graph _ _ _).mpr (trans _ _ _ ab bc)
  have ml : M.Map (e.j L) M.omega (e.j U) := e.natural ▸ lift_map e lm
  have bound i (iw : M.mem i M.omega) : M.sub (M.app (e.j L) i) (e.j A) := by
    obtain ⟨a,aw,rfl⟩ := actual_inclusion_nat e iw
    rw [lift_app e lm aw]
    exact sub_image e (bd _ aw)
  have rt : Elementary M (M.app (e.j L) M.empty) Q π := by
    rw [← e.zero,lift_app e lm V.laws.infinity.1.1]
    exact root
  exact (actual_same_model_copied_branch_iff_unranked tree fw tr ml em ef edom bound rt).mpr
    (actual_aligned_no_rank e orig trans lm bd root start sub play)

/-- The old-enumeration receiver retains its original maps and descends
the branch on its own attempt tree. -/
theorem actual_aligned_original_branch {L O E J F π Q A U I : V.obj}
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
    (start : V.mem V.empty I) (sub : V.sub I V.omega)
    (play : NominalOldPlay e L O J I (e.j π) (e.j Q)) :
    SameModelCopiedBranch M (e.j L) (e.j O) (e.j J) (e.j E) (e.j π) (e.j Q) (e.j U) ∧
    OriginalAttemptBranch V O E J π Q := by
  obtain ⟨_,_,_,_,enums,uniq,domain,_⟩ := actual_inclusion_copy_inputs e orig forward trans lm em ef edom bd
  have copy := actual_aligned_receiving_branch e orig forward trans lm bd
    (actual_inclusion_elementary e root) start sub play enums uniq domain
  exact ⟨copy,actual_same_model_copy_descent e em ef edom bd copy⟩

end IU13B2.Dyadic.InternalTree.Loom.RankSets
