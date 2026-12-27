import IU4101FreshScalar

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101SingleMatching IU4101SingleTreeDock IU4101TemporaryTreeCompletion
open IU4101FiniteTreeExtension IU4101FreeSlotAction IU4101ConeSupport IU4101FreshScalar IU4102.Native Classical
noncomputable section
namespace IU4101FreeFreshMatch
universe u
variable {M : Model.{u}}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 100000000
set_option maxRecDepth 22000

/-- Append a chosen fresh source vertex to the actual fresh target
slot at an unaddressed rank (in particular zero). No extra
choice of temporary image or completion is required from the
caller. Both real physical matching and closed shape are retained. -/
theorem free_fresh_match {P : RawPlan M} {L W U : M.obj}
    {w r k l : N M} (ar : active P r) (free : unaddressed P.a L (rank P.I r))
    (act : TreeAction M.omega P.a L W U) (cl : ClosedShape P L W w)
    (com : Completes P.a P.I U w)
    (newSrc : ¬ SourceUsed w (cp r k)) (newTgt : ¬ TargetUsed w (cp r l)) :
    let v := appendPair w (cp r k) (cp r l)
    Pre w v ∧ ClosedShape P L W v ∧
      ∃ V, TreeAction M.omega P.a L W V ∧ Completes P.a P.I V v := by
  obtain ⟨x,defn⟩ := act.defined (active_mem ar) k.ok
  let a : N M := ⟨x,(act.types defn).2.2⟩
  have freeA : ¬ TargetUsed w (cp r a) := by
    rintro ⟨p,h⟩
    have rnk : lo p = r := (cl.1.2.1 _ _ h).trans (lo_cp _ _)
    have h' := com _ _ h _ (active_mem ar) (rnk.symm ▸ ar)
    rw [hi_cp] at h'
    have eq : hi p = k := N.ext (act.distinct h' defn)
    have pe : p = cp r k := (IU4101DenseMixed.pair_split p).symm.trans (by rw [rnk,eq])
    exact newSrc ⟨_,pe ▸ h⟩
  obtain ⟨V,v,done⟩ := actual_free_extension ar free act com (fun _ _ h => cl.1.2.1 _ _ h) a l defn freeA newTgt
  refine ⟨append_pre _ _ _,closed_append_from_action v cl ar done ?_,V,v,done⟩
  intro i ia ir u ua n h b ah ur desc
  obtain ⟨d,di,_,_⟩ := desc
  have ee : i = rank P.I r := by
    rw [lo_cp] at ir
    exact (active_read ir).1.symm
  exact (free ⟨u,d.v,ua,ee ▸ di⟩).elim

end IU4101FreeFreshMatch
