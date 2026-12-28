import RelayMembershipBranchMountNative
import RelayActualFactorCollapseNative
import RelayElementaryCompositionNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom

variable {M : ZFCModel.{0}}

theorem membership_branch_copy_actual_collapse {L J Q C B P U f μ : M.obj}
    (copy : ActualMembershipBranchCopy M L J Q C B) (d : ActualElementaryDiagram M L J)
    (raw : ∀ p, M.mem p P ↔ RawStagePoint M L p)
    (fm : M.Map f P U) (onto : M.Onto f P U)
    (eq : ∀ i k x y, M.mem i M.omega → M.mem k M.omega →
      M.mem x (M.app L i) → M.mem y (M.app L k) →
      (M.app f (M.ordered i x) = M.app f (M.ordered k y) ↔ LimitEvent M L J true i x k y))
    (mem : ∀ i k x y, M.mem i M.omega → M.mem k M.omega →
      M.mem x (M.app L i) → M.mem y (M.app L k) →
      (M.atPair μ (M.app f (M.ordered i x)) (M.app f (M.ordered k y)) ↔ LimitEvent M L J false i x k y)) :
    ∃ T c, M.Map c U T ∧ M.Onto c U T ∧ M.InjOn c U ∧ M.isTrans T ∧
      ∀ u v, M.mem u U → M.mem v U →
        (M.atPair μ u v ↔ M.mem (M.app c u) (M.app c v)) := by
  obtain ⟨E,em,ein,_,sense⟩ := membership_branch_copy_mount copy d raw fm onto eq mem
  obtain ⟨I,ii⟩ := M.cut Q (push U (M.env E))
    (fun s => ∃ u, M.mem u (s 1) ∧ M.atPair (s 2) u (s 0)) (by sets16410)
  change ∀ z, M.mem z I ↔ M.mem z Q ∧ ∃ u, M.mem u U ∧ M.atPair E u z at ii
  have lift u (uu : M.mem u U) : M.mem (M.app E u) I :=
    (ii _).mpr ⟨(em.2 _ uu).1,u,uu,(em.2 _ uu).2⟩
  have inv z (zi : M.mem z I) : ∃ u, M.mem u U ∧ M.app E u = z := by
    obtain ⟨_,u,uu,uz⟩ := (ii _).mp zi
    exact ⟨u,uu,map_at em uz⟩
  have sep : ∀ x y, M.mem x I → M.mem y I → x ≠ y →
      ∃ z, M.mem z I ∧ Separates M z x y := by
    intro x y xi yi ne
    obtain ⟨u,uu,ux⟩ := inv _ xi
    obtain ⟨v,vv,vy⟩ := inv _ yi
    have ne' : u ≠ v := fun e => ne (ux.symm.trans ((congrArg (M.app E) e).trans vy))
    obtain ⟨w,ww,s⟩ := actual_direct_limit_extensional d raw fm onto eq mem _ _ uu vv ne'
    refine ⟨_,lift _ ww,?_⟩
    subst x y
    exact s.elim
      (fun ab => .inl ⟨(sense _ _ ww uu).mp ab.1,fun v => ab.2 ((sense _ _ ww vv).mpr v)⟩)
      (fun ab => .inr ⟨(sense _ _ ww vv).mp ab.1,fun v => ab.2 ((sense _ _ ww uu).mpr v)⟩)
  obtain ⟨T,g,gm,gon,gi,tr,readG⟩ := collapse_extensional_factor_image sep
  have eI : M.Map E U I := ⟨em.1,fun x xx => ⟨lift _ xx,(em.2 _ xx).2⟩⟩
  obtain ⟨K,k⟩ := M.cartesian U T
  obtain ⟨c,cm,_,readC⟩ := internal_compose_graph eI gm k
  have eval u (uu : M.mem u U) : M.app c u = M.app g (M.app E u) := by
    have eu := (eI.2 _ uu).2
    have gu := (gm.2 _ (lift _ uu)).2
    exact map_at cm ((readC _ _).mpr ⟨_,eu,gu⟩)
  refine ⟨T,c,cm,?_,?_,tr,?_⟩
  · intro y yt
    obtain ⟨z,zi,zy⟩ := gon _ yt
    obtain ⟨u,uu,uz⟩ := inv _ zi
    exact ⟨u,uu,(eval _ uu).trans (congrArg (M.app g) uz |>.trans zy)⟩
  · intro u v uu vv e
    rw [eval _ uu,eval _ vv] at e
    exact ein _ _ uu vv (gi _ _ (lift _ uu) (lift _ vv) e)
  · intro u v uu vv
    rw [eval _ uu,eval _ vv]
    exact (sense _ _ uu vv).trans (readG _ _ (lift _ uu) (lift _ vv)).symm

end IU13B2.Dyadic.InternalTree.Loom
