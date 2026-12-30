import SharpActualEMTupleStep
import SharpActualEMSliceTruth
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {B i n s t a b x y d e U : V.obj}

theorem sharp_actual_em_tuple_push
    (am : V.Map a V.omega U) (bm : V.Map b V.omega U)
    (ab : ∀ h, V.mem h V.omega → sharpEMFrameVaries V B i n s t (V.app a h) (V.app b h))
    (xy : sharpEMFrameVaries V B i n s t x y)
    (dm : V.Map d V.omega U) (em : V.Map e V.omega U)
    (da : sharpAssignmentPush V a d x) (eb : sharpAssignmentPush V b e y) :
    ∀ h, V.mem h V.omega → sharpEMFrameVaries V B i n s t (V.app d h) (V.app e h) := by
  intro h hw
  rcases V.pred h hw with rfl|⟨k,kw,rfl⟩
  · rw [map_at dm da.1,map_at em eb.1]
    exact xy
  · rw [map_at dm (da.2 _ _ _ kw rfl (am.2 _ kw).2),
      map_at em (eb.2 _ _ _ kw rfl (bm.2 _ kw).2)]
    exact ab k kw

end IU13B2.Dyadic.InternalTree.Loom
