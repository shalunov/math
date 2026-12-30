import RelayCanonicalAttemptBranchNative
import RelayCopiedPathChoiceNative
import RelayCopyElementaryTransferNative
import RelayScalarCopyMapRosterNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000
open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

/-- Input to the original attempt-branch receivers. The path, composite
elementary maps and chain of actual nodes all belong to the same M. -/
def CopiedAttemptWitness (M : ZFCModel.{0}) (L O E J π Q R μ P C V S : M.obj) :=
  M.Map P M.omega M.omega ∧ M.app P M.empty = M.empty ∧
  (∀ k l, M.mem l M.omega → M.mem k l → M.atPair O (M.app P k) (M.app P l)) ∧
  M.Map C M.omega V ∧
  (∀ k, M.mem k M.omega → Elementary M (M.app L (M.app P k)) Q (M.app C k)) ∧
  (∀ x, M.mem x (M.app L M.empty) → M.atPair π x (M.app (M.app C M.empty) x)) ∧
  CopiedPathSquares M L J P C ∧ M.Map S M.omega R ∧
  (∀ k, M.mem k M.omega → M.atPair μ (M.app S (M.succ k)) (M.app S k)) ∧
  (∀ X, M.mem X R → ActualAttemptNode M M.omega M.empty O E J π Q X) ∧
  (∀ X Y, M.mem X R → M.mem Y R → (M.atPair μ X Y ↔ ActualAttemptExtends M X Y))

/-- The stock I consists of stages of the original tree. Given extendibility
within I and elementary charts on its positions, construct a path, an elementary
roster, and an internal branch of the specified complete attempt tree. -/
theorem actual_copied_attempt_from_rosters
    {L O J F E π Q R μ A I L' B' D' N W : M.obj}
    (orig : OriginalTreeDiagram M L O J F)
    (r : ∀ X, M.mem X R ↔ ActualAttemptNode M M.omega M.empty O E J π Q X)
    (m : ∀ X Y, M.atPair μ X Y ↔ M.mem X R ∧ M.mem Y R ∧ ActualAttemptExtends M X Y)
    (em : ∀ i, M.mem i M.omega → ∃ e, M.atPair E i e ∧ M.Map e M.omega (M.app L i))
    (ef : ∀ i e e', M.atPair E i e → M.atPair E i e' → e = e')
    (ac : ∀ i, M.mem i M.omega → M.sub (M.app L i) A)
    (sub : M.sub I M.omega) (start : M.mem M.empty I)
    (step : ∀ i, M.mem i I → ∃ j, M.mem j I ∧ M.atPair O i j)
    (trans : ∀ i j k, M.mem i I → M.mem j I → M.mem k I →
      M.atPair O i j → M.atPair O j k → M.atPair O i k)
    (nm : M.Map N I W) (bm : M.Map B' I D')
    (el : ∀ i, M.mem i I → Elementary M (M.app L i) (M.app L' i) (M.app N i))
    (be : ∀ i, M.mem i I → Elementary M (M.app L' i) Q (M.app B' i))
    (root : ∀ x, M.mem x (M.app L M.empty) →
      M.atPair π x (M.app (M.app B' M.empty) (M.app (M.app N M.empty) x)))
    (edge : ∀ i j f x, M.mem i I → M.mem j I → M.atPair O i j → StageArrow M J i j f →
      M.mem x (M.app L i) →
      M.app (M.app B' j) (M.app (M.app N j) (M.app f x)) =
        M.app (M.app B' i) (M.app (M.app N i) x)) :
    ∃ P C V S, CopiedAttemptWitness M L O E J π Q R μ P C V S ∧
      ∀ k, M.mem k M.omega → ∀ x, M.mem x (M.app L (M.app P k)) →
        M.app (M.app C k) x =
          M.app (M.app B' (M.app P k)) (M.app (M.app N (M.app P k)) x) := by
  obtain ⟨P,pm,po,zero,legal⟩ := actual_copied_path_choice sub start step trans
  obtain ⟨V,G,gm,gr⟩ := actual_copied_elementary_roster (X := M.app L) (Y := M.app L')
    nm bm (fun _ ii => ac _ (sub _ ii)) el be
  obtain ⟨C,cm,cr⟩ := actual_path_roster pm gm
  have ce k (kw : M.mem k M.omega) :
      Elementary M (M.app L (M.app P k)) Q (M.app C k) := by
    rw [cr _ kw]
    exact (gr _ (pm.2 _ kw).1).1
  have read k (kw : M.mem k M.omega) x (xx : M.mem x (M.app L (M.app P k))) :
      M.app (M.app C k) x =
        M.app (M.app B' (M.app P k)) (M.app (M.app N (M.app P k)) x) := by
    rw [cr _ kw]
    exact (gr _ (pm.2 _ kw).1).2 _ xx
  have base x (xx : M.mem x (M.app L M.empty)) :
      M.atPair π x (M.app (M.app C M.empty) x) := by
    rw [cr _ M.laws.infinity.1.1,zero,(gr _ start).2 _ xx]
    exact root _ xx
  have sq : CopiedPathSquares M L J P C := by
    intro k kw f x ff xx
    have sw := M.laws.infinity.1.2 _ kw
    have ij := legal _ _ sw (at_top _ _)
    have fx := (orig.admissible _ _ _ (po.2 _ kw).1 (po.2 _ sw).1 (.inr ij) ff).1.2 _ xx
    rw [read _ sw _ fx.1,read _ kw _ xx]
    exact edge _ _ _ _ (pm.2 _ kw).1 (pm.2 _ sw).1 ij ff xx
  obtain ⟨S,sm,branch⟩ := actual_canonical_attempt_branch orig r m em ef ac po zero legal cm ce base sq
  exact ⟨P,C,V,S,⟨po,zero,legal,cm,ce,base,sq,sm,branch,
    fun _ h => (r _).mp h,fun _ _ xx yy =>
      ⟨fun xy => ((m _ _).mp xy).2.2,fun e => (m _ _).mpr ⟨xx,yy,e⟩⟩⟩,read⟩

end IU13B2.Dyadic.InternalTree.Loom
