import RelayLimitRelationOperationsNative
import RelayDirectedLimitTupleStocksNative
import RelayDirectedLimitRelationStockNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B2.Dyadic.InternalTree.SyntaxAll
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

theorem actual_directed_stage_operation_roster {I n L K G H U V A B W i j : M.obj}
    (o : LimitRelationOp) (lm : M.Map L I U) (km : M.Map K I V)
    (gm : M.Map G I A) (hm : M.Map H I B)
    (code : ∀ k, M.mem k I → codes M n (M.app L k) (M.app K k))
    (bound : ∀ k, M.mem k I → M.sub (M.app K k) W)
    (valid : StageOperationValid M o n i j)
    (sub : ∀ k, M.mem k I → M.sub (M.app G k) (M.app K k)) :
    ∃ C, M.Map C I (M.power W) ∧
      ∀ k, M.mem k I → StageRelationOperation M o n (M.app L k) (M.app K k)
        (M.app G k) (M.app H k) i j (M.app C k) := by
  obtain ⟨R,r⟩ := M.relate I (M.power W)
    (push n (push L (push K (push G (push H (push i (M.env j)))))))
    (fun s => StageOperationGraph M o (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 0) (s 1))
    (by obtain ⟨φ,h⟩ := stage_operation_graph_form o 5 6 7 8 9 10 11 0 1; exact ⟨φ,h M⟩)
  change M.Rel I (M.power W) R (StageOperationGraph M o n L K G H i j) at r
  obtain ⟨C,cm,reader⟩ := select r (by
    intro k kw
    obtain ⟨D,dk,dd⟩ := actual_stage_relation_operation o (code _ kw) valid (sub _ kw)
    exact ⟨D,(M.laws.power_spec _ _).mpr (fun x h => bound _ kw _ (dk _ h)),_,_,_,_,
      (lm.2 _ kw).2,(km.2 _ kw).2,(gm.2 _ kw).2,(hm.2 _ kw).2,dd⟩)
  refine ⟨C,cm,?_⟩
  intro k kw
  obtain ⟨X,U,a,b,lx,ku,ga,hb,c⟩ := reader _ kw
  rwa [← map_at lm lx,← map_at km ku,← map_at gm ga,← map_at hm hb] at c

end IU13B2.Dyadic.InternalTree.Loom
