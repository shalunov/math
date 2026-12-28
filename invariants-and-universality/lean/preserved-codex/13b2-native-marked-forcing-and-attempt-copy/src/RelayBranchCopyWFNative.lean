import RelayActualRankBranchWFNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8500000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom

variable {M : ZFCModel.{0}}

theorem model_no_membership_descent {Q s : M.obj} (sm : M.Map s M.omega Q) :
    ¬ ∀ n, M.mem n M.omega → M.mem (M.app s (M.succ n)) (M.app s n) := by
  intro desc
  obtain ⟨R,rr⟩ := M.cut Q (push M.omega (M.env s))
    (fun q => ∃ n, M.mem n (q 1) ∧ M.atPair (q 2) n (q 0)) (by sets16410)
  change ∀ x, M.mem x R ↔ M.mem x Q ∧
    ∃ n, M.mem n M.omega ∧ M.atPair s n x at rr
  have seen n (nw : M.mem n M.omega) :
      M.mem (M.app s n) R := (rr _).mpr ⟨(sm.2 _ nw).1,n,nw,(sm.2 _ nw).2⟩
  obtain ⟨x,xr,least⟩ := M.laws.foundation R (nonempty_set (seen _ M.laws.infinity.1.1))
  obtain ⟨_,n,nw,nx⟩ := (rr _).mp xr
  have sw := M.laws.infinity.1.2 _ nw
  exact least _ ((map_at sm nx) ▸ desc _ nw) (seen _ sw)

/-- Original same-model branch copy: all mount maps are in one actual graph into
the same ambient membership carrier, and the copy squares commute literally
with the original represented iteration arrows. -/
structure ActualBranchCopy (M : ZFCModel.{0}) (L J Q C B : M.obj) : Prop where
  maps : M.Map B M.omega C
  stage : ∀ i, M.mem i M.omega → Elementary M (M.app L i) Q (M.app B i)
  commute : ∀ i k f x, M.mem i M.omega → M.mem k M.omega →
    StageLE M i k → StageArrow M J i k f → M.mem x (M.app L i) →
    M.app (M.app B k) (M.app f x) = M.app (M.app B i) x

theorem branch_copy_blocks_descending {L J Q C B A K Y : M.obj}
    (copy : ActualBranchCopy M L J Q C B)
    (d : ActualElementaryDiagram M L J)
    (km : M.Map K M.omega M.omega) (ym : M.Map Y M.omega A)
    (loc : ∀ n, M.mem n M.omega → M.mem (M.app Y n) (M.app L (M.app K n)))
    (inc : ∀ n, M.mem n M.omega → M.mem (M.app K n) (M.app K (M.succ n))) :
    ¬ ∀ n f, M.mem n M.omega → StageArrow M J (M.app K n) (M.app K (M.succ n)) f →
      M.mem (M.app Y (M.succ n)) (M.app f (M.app Y n)) := by
  intro desc
  obtain ⟨S,sr⟩ := M.relate M.omega Q (push K (push Y (M.env B)))
    (fun q => ∃ i x u, M.atPair (q 2) (q 0) i ∧ M.atPair (q 3) (q 0) x ∧
      M.atPair (q 4) i u ∧ M.atPair u x (q 1)) (by sets16410)
  change M.Rel M.omega Q S (fun n y => ∃ i x u, M.atPair K n i ∧ M.atPair Y n x ∧
    M.atPair B i u ∧ M.atPair u x y) at sr
  have rr n y (nw : M.mem n M.omega) (p : ∃ i x u, M.atPair K n i ∧ M.atPair Y n x ∧
    M.atPair B i u ∧ M.atPair u x y) :
    y = M.app (M.app B (M.app K n)) (M.app Y n) := by
    obtain ⟨i,x,u,ni,nx,iu,uy⟩ := p
    rw [← map_at km ni] at iu
    rw [← map_at ym nx, ← map_at copy.maps iu] at uy
    exact (map_at (copy.stage _ (km.2 _ nw).1).1 uy).symm
  obtain ⟨sm,ss⟩ := sr.map (by
    intro n nw
    have b := copy.stage _ (km.2 _ nw).1
    have v := b.1.2 _ (loc _ nw)
    exact ⟨_,v.1,⟨_,_,_,(km.2 _ nw).2,(ym.2 _ nw).2,
      (copy.maps.2 _ (km.2 _ nw).1).2,v.2⟩,fun y _ p => rr _ y nw p⟩)
  have rd n (nw : M.mem n M.omega) := rr n _ nw (ss _ nw)
  apply model_no_membership_descent sm
  intro n nw
  have sw := M.laws.infinity.1.2 _ nw
  have kn := (km.2 _ nw).1
  have ks := (km.2 _ sw).1
  have le : StageLE M (M.app K n) (M.app K (M.succ n)) := .inr (inc _ nw)
  obtain ⟨f,ff⟩ := d.arrow _ _ kn ks le
  have fe := d.admissible _ _ _ kn ks le ff
  have xf := (fe.1.2 _ (loc _ nw)).1
  have lifted := ((copy.stage _ ks).mem_iff (loc _ sw) xf).mpr (desc _ _ nw ff)
  rw [copy.commute _ _ _ _ kn ks le ff (loc _ nw)] at lifted
  rwa [rd _ sw,rd _ nw]

theorem original_direct_limit_wf_of_actual_copy
    {L J Q C B A P U q μ : M.obj}
    (copy : ActualBranchCopy M L J Q C B)
    (d : ActualElementaryDiagram M L J)
    (raw : ∀ p, M.mem p P ↔ RawStagePoint M L p)
    (bound : ∀ i, M.mem i M.omega → M.sub (M.app L i) A)
    (qm : M.Map q P U) (onto : M.Onto q P U)
    (mem : ∀ i k x y, M.mem i M.omega → M.mem k M.omega →
      M.mem x (M.app L i) → M.mem y (M.app L k) →
      (M.atPair μ (M.app q (M.ordered i x)) (M.app q (M.ordered k y)) ↔
        LimitEvent M L J false i x k y)) :
    InternallyWellFounded M U μ := by
  by_contra bad
  obtain ⟨I,X,im,xm,inside,ds⟩ :=
    internal_direct_limit_descending_representatives raw bound qm onto mem bad
  obtain ⟨K,Y,km,ym,loc,inc,desc⟩ := actual_stage_descending d bound im xm inside ds
  exact branch_copy_blocks_descending copy d km ym loc inc desc

end IU13B2.Dyadic.InternalTree.Loom
