import IU13BSparseNumbers

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 3000000

open IU11121.Forcing.Syntax IU13B.ModelBT.Wadge.Projective.Candidate

theorem down (M : ZFCModel.{0}) (i : Nat) :
    Up M (fun s => Downward M (s i)) := by
  unfold Downward
  apply Up.all
  · apply Up.guard (atom M 0 (i+1))
    apply Up.either (isZero M 0)
    apply Up.some
    exact (atom M 0 (i+2)).up.both (isNext M 1 0)
  exact fun _ tr _ m _ k => tr _ (m i) _ (not_imp.mp k).1

def Screen (M : ZFCModel.{0}) (C E D b : M.obj) :=
  ∃ o u, Downward M o ∧ Checked M C o u ∧
    ∀ x p, M.atPair b x p → M.mem p C → Demand M E D p (fun q => Affirms M E D q x u)

theorem upScreen (M : ZFCModel.{0}) (C E D b : Nat) :
    Up M (fun s => Screen M (s C) (s E) (s D) (s b)) := by
  unfold Screen
  apply Up.some
  apply Up.some
  apply Up.both (down M 1)
  apply Up.both (upCheck M (C+2) 1 0)
  apply Up.all₂
  · apply Up.guard (edge M (b+4) 1 0)
    apply Up.guard (atom M 0 (C+4))
    apply upDemand
    exact upAffirms M (E+6) (D+6) 0 3 4
  exact fun _ t _ m _ _ n => entry_inside t (m (b+2)) (not_imp.mp n).1

end IU13B1.Sparse
