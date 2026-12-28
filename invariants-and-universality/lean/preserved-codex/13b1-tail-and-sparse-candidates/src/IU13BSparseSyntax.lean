import IU13BSparseUp

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 3000000

theorem upEcho (M : ZFCModel.{0}) (E D R p a b : Nat) :
    Up M (fun s => Echo M (s E) (s D) (s R) (s p) (s a) (s b)) := by
  unfold Echo
  apply Up.all₂
  · apply Up.guard (edge M (E+2) 1 (p+2))
    apply Up.guard (reads M (E+2) 1 0 (a+2))
    apply upDemand
    exact upAnswer M (E+4) (R+4) 2 (b+4) 0
  intro _ t _ m _ _ n
  obtain ⟨e,k⟩ := not_imp.mp n
  exact ⟨(entry_inside t (m E) e).1,read_inside t (m a) (not_imp.mp k).1⟩

theorem upMirrors (M : ZFCModel.{0}) (E D R : Nat) :
    Up M (fun s => Mirrors M (s E) (s D) (s R)) := by
  unfold Mirrors
  apply Up.all₃
  · exact Up.guard (edge M (E+3) 2 2) (Up.guard (triple M (R+3) 2 1 0)
      ((upEcho M (E+3) (D+3) (R+3) 2 1 0).both (upEcho M (E+3) (D+3) (R+3) 2 0 1)))
  exact fun _ t _ m _ _ _ n => row_inside t (m R) (not_imp.mp (not_imp.mp n).2).1

theorem upSplits (M : ZFCModel.{0}) (E D R : Nat) :
    Up M (fun s => Splits M (s E) (s D) (s R)) := by
  unfold Splits
  apply Up.all₃
  · apply Up.guard (edge M (E+3) 2 2)
    apply Up.guard (triple M (R+3) 2 1 0)
    apply upDemand
    exact (upExcept M (E+5) (R+5) 3 2 0).either (upExcept M (E+5) (R+5) 2 3 0)
  exact fun _ t _ m _ _ _ n => row_inside t (m R) (not_imp.mp (not_imp.mp n).2).1

theorem upAffirms (M : ZFCModel.{0}) (E D p a b : Nat) :
    Up M (fun s => Affirms M (s E) (s D) (s p) (s a) (s b)) := by
  unfold Affirms
  apply Up.some
  apply Up.both (reads M (E+1) (p+1) 0 (b+1)).up
  apply Up.some
  exact (triple M 0 (p+2) (a+2) 1).up.both (upMirrors M (E+2) (D+2) 0)

theorem upOpposes (M : ZFCModel.{0}) (E D p a b : Nat) :
    Up M (fun s => Opposes M (s E) (s D) (s p) (s a) (s b)) := by
  unfold Opposes
  apply Up.some
  apply Up.both (upSplits M (E+1) (D+1) 0)
  apply Up.all₂
  · exact Up.guard (edge M (E+3) 1 (p+3))
      (Up.guard (reads M (E+3) 1 0 (b+3)) (triple M 2 1 (a+3) 0).up)
  intro _ t _ m _ _ n
  obtain ⟨e,k⟩ := not_imp.mp n
  exact ⟨(entry_inside t (m (E+1)) e).1,read_inside t (m (b+1)) (not_imp.mp k).1⟩

end IU13B1.Sparse
