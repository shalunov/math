import RelayAttemptIterabilityNative
import RelayLimitElementaryMountNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

theorem actual_attempt_branch_elementary_limit {O E J π Q R μ S U L A F : M.obj}
    (orig : OriginalTreeDiagram M L O J F)
    (forward : ∀ i j, M.atPair O i j → M.mem i j)
    (r : ∀ X, M.mem X R → ActualAttemptNode M M.omega M.empty O E J π Q X)
    (m : ∀ X Y, M.mem X R → M.mem Y R → (M.atPair μ X Y ↔ ActualAttemptExtends M X Y))
    (sm : M.Map S M.omega R) (b : ∀ n, M.mem n M.omega →
      M.atPair μ (M.app S (M.succ n)) (M.app S n))
    (lm : M.Map L M.omega U) (em : ∀ i, M.mem i M.omega →
      ∃ e, M.atPair E i e ∧ M.Map e M.omega (M.app L i) ∧ M.Onto e M.omega (M.app L i))
    (ef : ∀ i e e', M.atPair E i e → M.atPair E i e' → e = e')
    (ac : ∀ i, M.mem i M.omega → M.sub (M.app L i) A) :
    ∃ P L' J' B D f ν T c K V Mnt, M.Map P M.omega M.omega ∧
      M.app P M.empty = M.empty ∧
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
        M.atPair π x (M.app K (M.app f (M.ordered M.empty x)))) := by
  obtain ⟨P,C,G,pm,base,legal,gm,ga,gc,root⟩ := actual_attempt_branch_copy r m sm b lm em ef ac
  obtain ⟨L',J',l'm,lv,d,copy⟩ := actual_attempt_branch_rebase orig lm pm legal gm ga gc
  have bd : ∀ i, M.mem i M.omega → M.sub (M.app L' i) A := by
    intro i iw
    rw [lv _ iw]
    exact ac _ (pm.2 _ iw).1
  obtain ⟨B,D,f,ν,raw,fm,fo,eq,ev⟩ := actual_internal_direct_limit d ⟨_,l'm⟩ bd
  obtain ⟨T,c,cm,co,ci,tr,sense⟩ := membership_branch_copy_actual_collapse copy d raw fm fo eq ev
  obtain ⟨K,km,ki,mount,reads⟩ := membership_branch_copy_mount copy d raw fm fo eq ev
  obtain ⟨V,Mnt,stageMount,_⟩ := actual_limit_mount_from_collapse d raw fm fo eq ev cm co ci sense bd
  have elementary i (iw : M.mem i M.omega) := actual_limit_mount_elementary d stageMount l'm bd iw
  refine ⟨P,L',J',B,D,f,ν,T,c,K,V,Mnt,pm,base,?_,legal,lv,d,raw,fm,fo,ev,cm,co,ci,tr,sense,
    stageMount,elementary,km,ki,reads,?_⟩
  · exact strictly_growing_internal_path_cofinal pm base
      (fun k kw => forward _ _ (legal _ _ (M.laws.infinity.1.2 _ kw) (at_top _ _)))
  · intro x xl
    have ew := M.laws.infinity.1.1
    have xl' : M.mem x (M.app L' M.empty) := by rwa [lv _ ew,base]
    rw [mount _ _ ew xl']
    exact root _ ((ga _ ew).1.map.2 _ (base.symm ▸ xl)).2

end IU13B2.Dyadic.InternalTree.Loom
