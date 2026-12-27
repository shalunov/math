import IU13BLUndecided

/-! One fixed tree numbering, one pair of products and one Cantor
topology suffice for both arms. The graph case and the kernel case
are discharged by the existing internal line theorems. -/
namespace IU13B.ModelBT.Wadge.Rank
open IU16410 IU16410.ZFCModel Line.Lz Line.Intervals Line.Dyad
universe u
variable {M : ZFCModel.{u}} {L : Line M}
  {I J F f g A D A' D' P Q r t B T C W d H Y N E : M.obj}

theorem joint_obstruction (w : words M H) (m : M.Map d H M.omega) (inj : M.InjOn d H)
    (wf : WF M H d W) (co : complement M (M.power M.omega) W Y)
    (ct : ∀ U, M.mem U T ↔ CantorOpen M U) (c : Generated M (M.power M.omega) T C)
    (z : M.Product (M.power M.omega) (M.power M.omega) P)
    (piece : PieceAgreement M T) (l : L.Valid) (bad : ¬Conclusion M) :
    Undecided M T C P W Y := by
  apply Classical.byContradiction
  intro no
  apply bad
  apply (conclusion_iff_tests M).mpr
  constructor
  · refine ⟨T,C,ct,c,?_⟩
    intro Q q A a s h
    have eq : Q = P := M.laws.ext _ _ fun u => (q u).trans (z u).symm
    subst Q
    exact Classical.byContradiction fun fail => no
      (undecided_of_pair w m wf co ct z a s (cantor_traces c h) fail
        fun _ cd => cantor_both w m inj wf ct c z cd s h piece.cantor)
  · obtain ⟨t,B,top,b⟩ := line_events M L
    refine ⟨L,l,t,B,top,b,?_⟩
    intro R p A a s h
    apply Classical.byContradiction
    intro fail
    obtain ⟨I,Q,r,b',D,seg,sp,_,sigma,q,d,sec,test,x⟩ := unit_obstruction l top b p a s h fail
    exact no (interval_obstruction w m inj wf co ct c z piece l top seg sp sigma q d sec test x)

end IU13B.ModelBT.Wadge.Rank
