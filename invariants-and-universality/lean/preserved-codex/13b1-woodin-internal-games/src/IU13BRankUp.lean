import IU13BRankUpSet

/-! Upward preservation of no-branch for the very same tree code.
Neither membership model needs an external well-foundedness
assumption. No size preservation of the ground rank bound is needed. -/
namespace IU13B.ModelBT.Wadge.Rank.Height
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B.ModelBT.Line.Lz
variable {M E : ZFCModel.{0}} (e : Inclusion M E)
variable {F d W x A s u n m β J v : M.obj} {b α : E.obj}

theorem no_new_branch (w : words M F) (m : M.Map d F M.omega)
    (inj : M.InjOn d F) (wf : WF M F d W) (hx : M.mem x W)
    (ww : words E (e.j F)) : ¬branch E E.omega (e.j d) (e.j x) := by
  obtain ⟨t,top⟩ := cantor_topology M
  obtain ⟨b,B⟩ := generated M (fun _ h => ((top _).mp h).1)
  obtain ⟨A,a,k⟩ := singleton_event top B ((wf _).mp hx).1
  have sub : M.sub A W := fun _ y => ((k _).mp y).symm ▸ hx
  obtain ⟨_,_,_,_,_,tab,_⟩ := borel_ranks w m inj wf top B a sub
  exact ranks.forbid e tab ((k _).mpr rfl) w m ww

end IU13B.ModelBT.Wadge.Rank.Height
