import RelayAttemptElementaryIterabilityNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

def OriginalGoodAttemptLimit (M : ZFCModel.{0}) (L O π Q : M.obj) :=
  ∃ P L' J' B D f ν T c K V Mnt,
    M.Map P M.omega M.omega ∧ M.app P M.empty = M.empty ∧
    (∀ n, M.mem n M.omega → StageLE M n (M.app P n)) ∧
    (∀ k l, M.mem l M.omega → M.mem k l → M.atPair O (M.app P k) (M.app P l)) ∧
    (∀ n, M.mem n M.omega → M.app L' n = M.app L (M.app P n)) ∧
    ActualElementaryDiagram M L' J' ∧
    (∀ p, M.mem p B ↔ RawStagePoint M L' p) ∧ M.Map f B D ∧ M.Onto f B D ∧
    (∀ i k x y, M.mem i M.omega → M.mem k M.omega →
      M.mem x (M.app L' i) → M.mem y (M.app L' k) →
      (M.atPair ν (M.app f (M.ordered i x)) (M.app f (M.ordered k y)) ↔
        LimitEvent M L' J' false i x k y)) ∧
    M.Map c D T ∧ M.Onto c D T ∧ M.InjOn c D ∧ M.isTrans T ∧
    (∀ x y, M.mem x D → M.mem y D → (M.atPair ν x y ↔ M.mem (M.app c x) (M.app c y))) ∧
    ActualLimitMount M L' J' T V Mnt ∧
    (∀ i, M.mem i M.omega → Elementary M (M.app L' i) T (M.app Mnt i)) ∧
    M.Map K D Q ∧ M.InjOn K D ∧
    (∀ x y, M.mem x D → M.mem y D → (M.atPair ν x y ↔ M.mem (M.app K x) (M.app K y))) ∧
    (∀ x, M.mem x (M.app L M.empty) →
      M.atPair π x (M.app K (M.app f (M.ordered M.empty x))))

theorem actual_attempt_tree_dichotomy {L O J E F π Q A U : M.obj}
    (d : OriginalTreeDiagram M L O J F)
    (forward : ∀ i j, M.atPair O i j → M.mem i j)
    (lm : M.Map L M.omega U)
    (em : ∀ i, M.mem i M.omega →
      ∃ e, M.atPair E i e ∧ M.Map e M.omega (M.app L i) ∧ M.Onto e M.omega (M.app L i))
    (ef : ∀ i e e', M.atPair E i e → M.atPair E i e' → e = e')
    (edom : ∀ i e, M.atPair E i e → M.mem i M.omega)
    (bounded : ∀ i, M.mem i M.omega → M.sub (M.app L i) A) :
    ∃ R μ,
      (∀ P, M.mem P R ↔ ActualAttemptNode M M.omega M.empty O E J π Q P) ∧
      (∀ X Y, M.atPair μ X Y ↔ M.mem X R ∧ M.mem Y R ∧ ActualAttemptExtends M X Y) ∧
      (OriginalGoodAttemptLimit M L O π Q ∨
       ∃ θ r, M.Ordinal θ ∧ M.Map r R θ ∧
        ∀ x y, M.mem x R → M.mem y R → M.atPair μ x y → M.mem (M.app r x) (M.app r y)) := by
  have enums i e k x (ie : M.atPair E i e) (kx : M.atPair e k x) : M.mem x A := by
    have iw := edom _ _ ie
    obtain ⟨e',ie',m,_⟩ := em _ iw
    obtain rfl := ef _ _ _ ie ie'
    exact bounded _ iw _ (pair_domain m kx).2
  obtain ⟨R,μ,r,m⟩ := complete_actual_attempt_tree (O := O) (J := J) (π := π) (Q := Q) enums
  refine ⟨R,μ,r,m,?_⟩
  by_cases h : ∃ s, M.Map s M.omega R ∧
    ∀ n, M.mem n M.omega → M.atPair μ (M.app s (M.succ n)) (M.app s n)
  · obtain ⟨s,sm,step⟩ := h
    exact .inl (actual_attempt_branch_elementary_limit d forward (fun x xx => (r _).mp xx)
      (fun x y xx yy => ⟨fun xy => ((m _ _).mp xy).2.2,fun xy => (m _ _).mpr ⟨xx,yy,xy⟩⟩)
      sm step lm em ef bounded)
  · exact .inr (ranked_attempt_tree h)

end IU13B2.Dyadic.InternalTree.Loom
