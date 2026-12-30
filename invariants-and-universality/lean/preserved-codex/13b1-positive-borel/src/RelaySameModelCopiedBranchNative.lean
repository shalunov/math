import RelayBranchCopyElementaryMapNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

/-- The map acts on the receiver's own limit mount and extends π along
its root. Its graph is unique among maps with the displayed readings. -/
def BranchMapProvider (M : ZFCModel.{0}) (L J Q G π : M.obj) :=
  ∀ T W B, ActualLimitMount M L J T W B →
    ∃ k, Elementary M T Q k ∧
      (∀ i, M.mem i M.omega → ∀ a, M.mem a (M.app L i) →
        M.app k (M.app (M.app B i) a) = M.app (M.app G i) a) ∧
      (∀ a, M.mem a (M.app L M.empty) →
        M.atPair π a (M.app k (M.app (M.app B M.empty) a))) ∧
      ∀ h, M.Map h T Q → (∀ i, M.mem i M.omega → ∀ a, M.mem a (M.app L i) →
        M.app h (M.app (M.app B i) a) = M.app (M.app G i) a) → h = k

/-- A single selection of path and charts serves both original branch
interfaces, the complete attempt tree and all supplied limit mounts. -/
def SameModelCopiedBranch (M : ZFCModel.{0}) (L O J E π Q U : M.obj) :=
  ∃ P C V L' J' R μ S,
    CopiedAttemptWitness M L O E J π Q R μ P C V S ∧ M.app C M.empty = π ∧
    (∀ k, M.mem k M.omega → StageLE M k (M.app P k)) ∧
    M.Map L' M.omega U ∧ (∀ i, M.mem i M.omega → M.app L' i = M.app L (M.app P i)) ∧
    ActualElementaryDiagram M L' J' ∧ ActualBranchCopy M L' J' Q V C ∧
    ActualMembershipBranchCopy M L' J' Q V C ∧
    BranchMapProvider M L' J' Q C π ∧
    (∀ X, M.mem X R ↔ ActualAttemptNode M M.omega M.empty O E J π Q X) ∧
    (∀ X Y, M.atPair μ X Y ↔ M.mem X R ∧ M.mem Y R ∧ ActualAttemptExtends M X Y) ∧
    ¬ ∃ θ r, M.Ordinal θ ∧ M.Map r R θ ∧
        ∀ x y, M.mem x R → M.mem y R → M.atPair μ x y → M.mem (M.app r x) (M.app r y)

theorem actual_shared_branch_map_provider {L O J E π Q U A : M.obj}
    (bd : ∀ i, M.mem i M.omega → M.sub (M.app L i) A)
    (branch : SharedCopiedBranch M L O J E π Q U) :
    SameModelCopiedBranch M L O J E π Q U := by
  obtain ⟨P,C,V,L',J',R,μ,S,w,c0,cof,lm',read,d,copy,mem,rest⟩ := branch
  refine ⟨P,C,V,L',J',R,μ,S,w,c0,cof,lm',read,d,copy,mem,?_,rest⟩
  have bound i (iw : M.mem i M.omega) : M.sub (M.app L' i) A := by
    rw [read _ iw]
    exact bd _ (w.1.2 _ iw).1
  intro T W B mount
  obtain ⟨k,ke,ev,uniq⟩ := actual_branch_copy_elementary_map d mount copy lm' bound
  refine ⟨k,ke,ev,?_,uniq⟩
  intro a aa
  have zw := M.laws.infinity.1.1
  rw [ev _ zw _ aa,← c0]
  exact ((copy.stage _ zw).1.2 _ aa).2

theorem actual_same_model_copied_branch {L O E J F π Q A U : M.obj}
    (orig : OriginalTreeDiagram M L O J F)
    (forward : ∀ i j, M.atPair O i j → M.mem i j)
    (trans : ∀ i j k, M.atPair O i j → M.atPair O j k → M.atPair O i k)
    (lm : M.Map L M.omega U)
    (em : ∀ i, M.mem i M.omega → ∃ q, M.atPair E i q ∧ M.Map q M.omega (M.app L i))
    (ef : ∀ i a b, M.atPair E i a → M.atPair E i b → a = b)
    (edom : ∀ i a, M.atPair E i a → M.mem i M.omega)
    (bd : ∀ i, M.mem i M.omega → M.sub (M.app L i) A)
    (root : Elementary M (M.app L M.empty) Q π)
    (lift : LocalCopyLifts M L O J π Q) :
    SameModelCopiedBranch M L O J E π Q U :=
  actual_shared_branch_map_provider bd
    (actual_shared_copied_branch_from_lifts orig forward trans lm em ef edom bd root lift)

end IU13B2.Dyadic.InternalTree.Loom
