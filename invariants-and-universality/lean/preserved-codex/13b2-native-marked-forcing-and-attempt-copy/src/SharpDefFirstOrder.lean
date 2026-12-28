import SharpLiteralDefUnique
import SharpRelativeParameterized
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

theorem sharp_atomic_definable (V : ZFCModel.{0}) (el er ml mr mk p c g : Nat) :
    V.D (fun s => sharpAtomic V (s el) (s er) (s ml) (s mr) (s mk) (s p) (s c) (s g)) := by
  unfold sharpAtomic
  int16410

theorem sharp_truth_step_definable (V : ZFCModel.{0}) (a l r q h t i : Nat) :
    V.D (fun s => sharpTruthStep V (s a) (s l) (s r) (s q) (s h) (s t) (s i)) := by
  unfold sharpTruthStep
  int16410

end IU13B2.Dyadic.InternalTree.Loom
