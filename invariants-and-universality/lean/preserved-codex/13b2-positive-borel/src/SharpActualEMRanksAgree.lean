import SharpActualEMLocalRanks
import SharpActualEMDepthClosure
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ j W Q D F T R b : V.obj}
  {H : V.obj → Prop} {G : SharpEMDecoder V} {ρ : V.obj → V.obj}

/-- At a closed limit, compare the local graph with the depth at a higher
tail cap. Both proposed values lie at or below j, so each can be tested
as a return height in the local graph. -/
theorem SharpEMLocalRanks.agree (ranks : SharpEMLocalRanks G A j W Q T R)
    (dep : SharpEMDepth G A H ρ) (og : V.Ordinal γ)
    (tail : forcingTail V (sharpLiteralConstructible V A) H (fun z => z = A) γ)
    (g : sharpEMCutFrame V A j W Q D F T)
    (lj : ¬ ∃ z, V.mem z j ∧ j = V.succ z)
    (cj : sharpEMDepthClosed V ρ j) (bj : V.mem b j) : V.app R b = ρ b := by
  obtain ⟨t,ht,jt⟩ := sharp_actual_em_receiver_cofinal og tail.blocks j g.1.1
  obtain ⟨_,_,_,_,_,h⟩ := sharp_actual_em_cut_at A (tail.ord _ ht).1
  have closed := (dep.at_cap g h jt lj ht).mpr cj
  have ob := ord_mem g.1.1 bj
  have os := sharp_em_succ_ordinal g.1.1
  obtain ⟨_,_,_,_,_,base⟩ := sharp_actual_em_cut_at A ob
  have lx := sharp_actual_em_order_last base.1.2
  have xw := sharp_actual_em_cut_sub base g bj
  have test (i : V.obj) (bi : V.mem b i) (is : V.mem i (V.succ j)) :
      V.mem (V.app R b) (V.succ i) ↔ V.mem (ρ b) (V.succ i) := by
    have it := ((V.mem_succ _ _).mp is).elim (h.1.1.1 _ jt _) (fun e => e.symm ▸ jt)
    obtain ⟨K,_,_,_,_,cut⟩ := sharp_actual_em_cut_at A (ord_mem os is)
    have lk := sharp_actual_em_order_last cut.1.2
    exact (ranks.read _ _ _ _ bi is lx lk).symm.trans
      ((sharp_actual_em_depth_rows_agree G g h jt closed xw K).trans
        (dep.read _ _ _ _ _ _ _ _ _ _ bi ((V.mem_succ _ _).mpr (.inl it)) ht lx lk h))
  have rs := (ranks.graph.2 b bj).1
  have ps := cj b bj
  have pr := (test _ (ranks.strict b bj) rs).mp ((V.mem_succ _ _).mpr (.inr rfl))
  have rp := (test _ (dep.strict b ob) ps).mpr ((V.mem_succ _ _).mpr (.inr rfl))
  rcases (V.mem_succ _ _).mp rp with lt|eq
  · rcases (V.mem_succ _ _).mp pr with gt|eq
    · exact (IU16410.not_self V _ ((ord_mem os rs).1 _ gt _ lt)).elim
    · exact eq.symm
  · exact eq

end IU13B2.Dyadic.InternalTree.Loom
