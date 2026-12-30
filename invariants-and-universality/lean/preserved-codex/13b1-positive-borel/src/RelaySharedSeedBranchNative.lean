import RelayActualBranchProviderNative
import RelayDirectedSeedCopyNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 31000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom
open RankSets
variable {M : ZFCModel.{0}}

/-- A presentation of one original successor T of X, with its target
charts. The incoming chart c is read on representatives of the arrow f.
There is no proposed map out of T among the data. -/
def DirectedSeedPresentation (M : ZFCModel.{0}) (X T Q f c : M.obj) :=
  ∃ κ η H H' p A I O L J C B U Z L' J' T' C' B' U' Z' q q' V V' i₀ e,
    ∃ D S : M.obj → M.obj,
    Inaccessible M κ ∧ levels M κ H ∧ Inaccessible M η ∧ levels M η H' ∧
    Elementary M (M.app H κ) (M.app H' η) p ∧
    (∀ n, M.mem n M.omega → M.app p n = n) ∧
    M.mem A (M.app H κ) ∧ (∃ a, M.mem a A) ∧
    CodedDirected M I O ∧ M.mem i₀ I ∧
    ActualDirectedElementaryDiagram M I O L J ∧
    ActualDirectedLimitMount M I O L J T C B ∧
    ActualDirectedElementaryDiagram M I O L' J' ∧
    ActualDirectedLimitMount M I O L' J' T' C' B' ∧
    M.Map L I U ∧ (∀ i, M.mem i I → M.sub (M.app L i) Z) ∧
    M.Map L' I U' ∧ (∀ i, M.mem i I → M.sub (M.app L' i) Z') ∧
    M.Map q I V ∧ M.Map q' I V' ∧
    (∀ i, M.mem i I → CopySeed M (M.app H κ) p A (D i) (S i)
      (M.app L i) (M.app L' i) (M.app q i) (M.app q' i)) ∧
    (∀ i j a b, M.mem i I → M.mem j I → M.atPair O i j →
      StageArrow M J i j a → StageArrow M J' i j b →
        ∃ P, M.mem P (M.app H κ) ∧ M.Map P (D j) (D i) ∧
          SeedFactorCode M P (M.app q i) (M.app q j) a ∧
          SeedFactorCode M (M.app p P) (M.app q' i) (M.app q' j) b) ∧
    Elementary M T' Q e ∧
    ∀ x, M.mem x X → ∃ i a, M.mem i I ∧ M.mem a (S i) ∧
      M.app f x = M.app (M.app B i) (M.app (M.app q i) a) ∧
      M.app c x = M.app e (M.app (M.app B' i) (M.app (M.app q' i) (M.app p a)))

/-- Obtain the actual elementary map out of T and its original square. -/
theorem actual_copy_lift_from_directed_seed_presentation {X T Q f c : M.obj}
    (fm : M.Map f X T) (data : DirectedSeedPresentation M X T Q f c) :
    ∃ b, Elementary M T Q b ∧ ∀ x, M.mem x X → M.app b (M.app f x) = M.app c x := by
  obtain ⟨κ,η,H,H',p,A,I,O,L,J,C,B,U,Z,L',J',T',C',B',U',Z',q,q',V,V',i₀,e,D,S,
    h,v,h',v',pre,fix,ax,a0,dr,start,d,mount,d',mount',lm,bd,lm',bd',qm,qm',
    seeds,factors,target,read⟩ := data
  obtain ⟨K,ke,eval,_⟩ := actual_full_directed_copy_from_seed_quotients
    h v h' v' pre fix ax a0 dr start d mount d' mount' lm bd lm' bd' qm qm' seeds factors
  obtain ⟨b,be,br⟩ := actual_elementary_composition ke target
  refine ⟨b,be,?_⟩
  intro x xx
  obtain ⟨i,a,ii,ai,old,new⟩ := read _ xx
  rw [br _ (fm.2 _ xx).1,old,eval _ ii _ ai,new]

/-- At each compatible position, the presentation may use a different
support family and target. This is the remaining input about the play. -/
def OriginalSeedSuccessors (M : ZFCModel.{0}) (L O J π Q : M.obj) :=
  ∀ i c, CopyPosition M L O J π Q i c →
    ∃ j f, M.mem j M.omega ∧ M.atPair O i j ∧ StageArrow M J i j f ∧
      DirectedSeedPresentation M (M.app L i) (M.app L j) Q f c

theorem actual_local_copy_lifts_from_seed_successors {L O J F π Q : M.obj}
    (orig : OriginalTreeDiagram M L O J F)
    (data : OriginalSeedSuccessors M L O J π Q) :
    LocalCopyLifts M L O J π Q := by
  intro i c pos
  obtain ⟨j,f,jw,ij,ff,presentation⟩ := data _ _ pos
  have fe := orig.admissible _ _ _ pos.1 jw (.inr ij) ff
  obtain ⟨b,el,sq⟩ := actual_copy_lift_from_directed_seed_presentation fe.1 presentation
  exact ⟨j,b,f,jw,ij,ff,el,sq⟩

/-- The two receivers use a single internally selected cofinal path and
one roster of full elementary embeddings, starting at the given π. -/
theorem actual_shared_copied_branch_from_seed_successors {L O J E F π Q A U : M.obj}
    (orig : OriginalTreeDiagram M L O J F)
    (forward : ∀ i j, M.atPair O i j → M.mem i j)
    (trans : ∀ i j k, M.atPair O i j → M.atPair O j k → M.atPair O i k)
    (lm : M.Map L M.omega U)
    (em : ∀ i, M.mem i M.omega → ∃ e, M.atPair E i e ∧ M.Map e M.omega (M.app L i))
    (ef : ∀ i e e', M.atPair E i e → M.atPair E i e' → e = e')
    (edom : ∀ i e, M.atPair E i e → M.mem i M.omega)
    (bd : ∀ i, M.mem i M.omega → M.sub (M.app L i) A)
    (root : Elementary M (M.app L M.empty) Q π)
    (data : OriginalSeedSuccessors M L O J π Q) :
    SharedCopiedBranch M L O J E π Q U :=
  actual_shared_copied_branch_from_lifts orig forward trans lm em ef edom bd root
    (actual_local_copy_lifts_from_seed_successors orig data)

end IU13B2.Dyadic.InternalTree.Loom
