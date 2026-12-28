import RelayMembershipBranchCollapseNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

def TreeStep (M : ZFCModel.{0}) (O i j : M.obj) := i = j ∨ M.atPair O i j

structure OriginalTreeDiagram (M : ZFCModel.{0}) (L O J F : M.obj) : Prop where
  ranks : ∀ i, M.mem i M.omega → M.isTrans (M.app L i)
  arrow : ∀ i k, M.mem i M.omega → M.mem k M.omega → TreeStep M O i k → ∃ f, StageArrow M J i k f
  admissible : ∀ i k f, M.mem i M.omega → M.mem k M.omega → TreeStep M O i k →
    StageArrow M J i k f → Elementary M (M.app L i) (M.app L k) f
  unique : ∀ i k f g, StageArrow M J i k f → StageArrow M J i k g → f = g
  cocycle : ∀ i k l f g h, M.mem i M.omega → M.mem k M.omega → M.mem l M.omega →
    TreeStep M O i k → TreeStep M O k l → StageArrow M J i k f → StageArrow M J k l g → StageArrow M J i l h →
    ∀ x, M.mem x (M.app L i) → M.app h x = M.app g (M.app f x)
  bound : ∀ i k f, StageArrow M J i k f → M.mem f F

def RebasedArrow (M : ZFCModel.{0}) (P J t f : M.obj) :=
  ∃ k l i j u, t = M.ordered k l ∧ (k = l ∨ M.mem k l) ∧
    M.atPair P k i ∧ M.atPair P l j ∧ u = M.ordered i j ∧ M.atPair J u f

theorem actual_attempt_branch_rebase {L O J F P C G U Q : M.obj}
    (orig : OriginalTreeDiagram M L O J F) (lm : M.Map L M.omega U)
    (pm : M.Map P M.omega M.omega)
    (legal : ∀ k l, M.mem l M.omega → M.mem k l → M.atPair O (M.app P k) (M.app P l))
    (gm : M.Map G M.omega C)
    (atom : ∀ k, M.mem k M.omega → AttemptAtomic M (M.app G k) (M.app L (M.app P k)) Q)
    (compat : ∀ k l, M.mem l M.omega → M.mem k l → ∀ f x y,
        M.atPair J (M.ordered (M.app P k) (M.app P l)) f → M.atPair f x y →
        M.mem x (M.app L (M.app P k)) → M.mem y (M.app L (M.app P l)) →
        M.app (M.app G k) x = M.app (M.app G l) y) :
    ∃ L' J', M.Map L' M.omega U ∧ (∀ i, M.mem i M.omega → M.app L' i = M.app L (M.app P i)) ∧
      ActualElementaryDiagram M L' J' ∧ ActualMembershipBranchCopy M L' J' Q C G := by
  obtain ⟨L',ll⟩ := M.relate M.omega U (push P (M.env L))
    (fun q => ∃ i, M.atPair (q 2) (q 0) i ∧ M.atPair (q 3) i (q 1)) (by sets16410)
  change M.Rel M.omega U L' (fun k a => ∃ i, M.atPair P k i ∧ M.atPair L i a) at ll
  obtain ⟨l'm,lr⟩ := ll.map (by
    intro k kw
    have hit := pm.2 _ kw
    have v := lm.2 _ hit.1
    exact ⟨_,v.1,⟨_,hit.2,v.2⟩,fun a _ ⟨i,ki,ia⟩ =>
      (map_at lm ia).symm.trans (congrArg (M.app L) (map_at pm ki).symm)⟩)
  have level k (kw : M.mem k M.omega) : M.app L' k = M.app L (M.app P k) := by
    obtain ⟨i,ki,ia⟩ := lr _ kw
    exact (map_at lm ia).symm.trans (congrArg (M.app L) (map_at pm ki).symm)
  obtain ⟨D,d⟩ := M.cartesian M.omega M.omega
  obtain ⟨J',jj⟩ := M.relate D F (push P (M.env J))
    (fun q => RebasedArrow M (q 2) (q 3) (q 0) (q 1))
    (by unfold RebasedArrow; sets16410)
  change M.Rel D F J' (RebasedArrow M P J) at jj
  have ij k l f (kw : M.mem k M.omega) (lw : M.mem l M.omega) :
      StageArrow M J' k l f ↔ StageLE M k l ∧ StageArrow M J (M.app P k) (M.app P l) f := by
    constructor
    · rintro ⟨t,rfl,tj⟩
      obtain ⟨t,y,_,ff,vv⟩ := jj.1 _ tj
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) vv
      obtain ⟨k',l',i,j,u,eq,le,ki,lj,eu,uf⟩ := (jj.2 _ _ ((d _).mpr ⟨k,l,kw,lw,rfl⟩) ff).mp tj
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
      rw [← map_at pm ki,← map_at pm lj] at eu
      exact ⟨le,_,eu,uf⟩
    · rintro ⟨le,u,eu,uf⟩
      refine ⟨_,rfl,(jj.2 _ _ ((d _).mpr ⟨k,l,kw,lw,rfl⟩) (orig.bound _ _ _ ⟨u,eu,uf⟩)).mpr ?_⟩
      exact ⟨k,l,_,_,u,rfl,le,(pm.2 _ kw).2,(pm.2 _ lw).2,eu,uf⟩
  have step (k l : M.obj) (lw : M.mem l M.omega) (le : StageLE M k l) :
      TreeStep M O (M.app P k) (M.app P l) :=
    le.elim (fun e => .inl (congrArg (M.app P) e)) (fun lt => .inr (legal _ _ lw lt))
  have diag : ActualElementaryDiagram M L' J' := by
    constructor
    · intro k kw
      rw [level _ kw]
      exact orig.ranks _ (pm.2 _ kw).1
    · intro k l kw lw le
      obtain ⟨f,ff⟩ := orig.arrow _ _ (pm.2 _ kw).1 (pm.2 _ lw).1 (step _ _ lw le)
      exact ⟨f,(ij _ _ _ kw lw).mpr ⟨le,ff⟩⟩
    · intro k l f kw lw le ff
      rw [level _ kw,level _ lw]
      exact orig.admissible _ _ _ (pm.2 _ kw).1 (pm.2 _ lw).1 (step _ _ lw le) ((ij _ _ _ kw lw).mp ff).2
    · intro k l f g ff gg
      obtain ⟨a,rfl,read⟩ := ff
      obtain ⟨t,u,tf,_,te⟩ := jj.1 _ read
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) te
      obtain ⟨_,_,kw,lw,eq⟩ := (d _).mp tf
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
      exact orig.unique _ _ _ _ ((ij _ _ _ kw lw).mp ⟨_,rfl,read⟩).2 ((ij _ _ _ kw lw).mp gg).2
    · intro k l n f g h kw lw nw kl ln ff gg hh x xl
      apply orig.cocycle _ _ _ _ _ _ (pm.2 _ kw).1 (pm.2 _ lw).1 (pm.2 _ nw).1 (step _ _ lw kl) (step _ _ nw ln)
        ((ij _ _ _ kw lw).mp ff).2 ((ij _ _ _ lw nw).mp gg).2 ((ij _ _ _ kw nw).mp hh).2
      rwa [level _ kw] at xl
  refine ⟨L',J',l'm,level,diag,⟨gm,?_,?_⟩⟩
  · intro i iw
    rw [level _ iw]
    exact atom _ iw
  · intro k l f x kw lw le ar xl
    rcases le with rfl|lt
    · rw [actual_diagram_loop_id diag kw ar _ xl]
    · have a := (diag.admissible _ _ _ kw lw (.inr lt) ar).1.2 _ xl
      obtain ⟨t,rfl,read⟩ := ((ij _ _ _ kw lw).mp ar).2
      exact (compat _ _ lw lt _ _ _ read a.2 (level _ kw ▸ xl) (level _ lw ▸ a.1)).symm

end IU13B2.Dyadic.InternalTree.Loom
