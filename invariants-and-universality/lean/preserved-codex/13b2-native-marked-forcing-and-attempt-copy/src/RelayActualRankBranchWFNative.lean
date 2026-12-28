import RelayActualRankStageNative

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom

variable {M : ZFCModel.{0}}

theorem rank_branch_wf_of_no_ordinal_trace
    {L J H θ A P U q μ : M.obj}
    (d : ActualElementaryDiagram M L J)
    (h : levels M θ H) (o : M.Ordinal θ)
    (rankStage : ∀ i, M.mem i M.omega →
      ∃ κ, M.mem κ θ ∧ Inaccessible M κ ∧ M.app L i = M.app H κ)
    (raw : ∀ p, M.mem p P ↔ RawStagePoint M L p)
    (bound : ∀ i, M.mem i M.omega → M.sub (M.app L i) A)
    (qm : M.Map q P U) (onto : M.Onto q P U)
    (mem : ∀ i k x y, M.mem i M.omega → M.mem k M.omega →
      M.mem x (M.app L i) → M.mem y (M.app L k) →
      (M.atPair μ (M.app q (M.ordered i x)) (M.app q (M.ordered k y)) ↔
        LimitEvent M L J false i x k y))
    (noTrace : ¬ ∃ K R, M.Map K M.omega M.omega ∧ M.Map R M.omega θ ∧
      (∀ n, M.mem n M.omega → M.mem (M.app K n) (M.app K (M.succ n))) ∧
      ∀ n f, M.mem n M.omega → StageArrow M J (M.app K n) (M.app K (M.succ n)) f →
        M.mem (M.app R (M.succ n)) (M.app f (M.app R n))) :
    InternallyWellFounded M U μ := by
  by_contra bad
  obtain ⟨I,X,im,xm,inside,ds⟩ :=
    internal_direct_limit_descending_representatives raw bound qm onto mem bad
  obtain ⟨K,Y,km,ym,loc,inc,desc⟩ := actual_stage_descending d bound im xm inside ds
  have low n (nw : M.mem n M.omega) :
      ∃ κ a, M.mem κ θ ∧ Inaccessible M κ ∧ M.app L (M.app K n) = M.app H κ ∧
        M.mem a κ ∧ M.mem (M.app Y n) (M.app H a) := by
    obtain ⟨κ,kθ,ki,lk⟩ := rankStage _ (km.2 _ nw).1
    have m := loc _ nw
    rw [lk] at m
    obtain ⟨b,bk,xs⟩ := (h.2 _ (below_top kθ) _).mp m
    have sb := inaccessible_succ_mem ki bk
    exact ⟨κ,_,kθ,ki,lk,sb,(h.2 _ (below_top (o.1 _ kθ _ sb)) _).mpr ⟨b,at_top _ _,xs⟩⟩
  have bnd n (nw : M.mem n M.omega) :
      ∃ a, M.mem a θ ∧ M.mem (M.app Y n) (M.app H a) := by
    obtain ⟨κ,a,kθ,_,_,ak,y⟩ := low n nw
    exact ⟨a,o.1 _ kθ _ ak,y⟩
  have pres n f a (nw : M.mem n M.omega)
      (ff : StageArrow M J (M.app K n) (M.app K (M.succ n)) f)
      (aθ : M.mem a θ) (ra : FirstLevel M H (M.app Y n) a) :
      M.mem (M.app f a) θ ∧ FirstLevel M H (M.app f (M.app Y n)) (M.app f a) := by
    have sw := M.laws.infinity.1.2 _ nw
    obtain ⟨κ,b,kθ,ki,lk,bk,yb⟩ := low n nw
    obtain ⟨η,eθ,_,rk⟩ := rankStage _ (km.2 _ sw).1
    have bθ := o.1 _ kθ _ bk
    have ak : M.mem a κ := by
      rcases o.2.2 _ _ aθ bθ with eq|lt|lt
      · exact eq.symm ▸ bk
      · exact (ord_mem o kθ).1 _ bk _ lt
      · exact (ra.2 _ lt yb).elim
    have el := d.admissible _ _ _ (km.2 _ nw).1 (km.2 _ sw).1 (.inr (inc _ nw)) ff
    have xc := loc _ nw
    rw [lk] at xc
    rw [lk,rk] at el
    exact (actual_rank_arrow_preserves o h ki kθ eθ el xc ak ra).2
  obtain ⟨R,rm,_,rdesc⟩ := actual_rank_trace d h o km ym loc inc desc bnd pres
  exact noTrace ⟨K,R,km,rm,inc,rdesc⟩

end IU13B2.Dyadic.InternalTree.Loom
