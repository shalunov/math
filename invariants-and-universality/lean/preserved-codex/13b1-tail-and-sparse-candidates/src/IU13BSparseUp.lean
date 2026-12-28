import IU13BSparseRules

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 3000000

theorem upBelow (M : ZFCModel.{0}) (E p X : Nat) :
    Up M (fun s => Below M (s E) (s p) (s X)) := by
  unfold Below
  apply Up.all
  · apply Up.guard (edge M (E+1) 0 (p+1))
    apply Up.some
    exact (edge M (E+2) 0 1).up.both (atom M 0 (X+2)).up
  exact fun _ t _ m _ n => (entry_inside t (m E) (not_imp.mp n).1).1

theorem upDemand (E D p : Nat) {J : Env M → M.obj → Prop}
    (l : Up M (fun s => J (fun i => s (i+2)) (s 0))) :
    Up M (fun s => Demand M (s E) (s D) (s p) (J s)) := by
  unfold Demand
  apply Up.some
  apply Up.both (atom M 0 (D+1)).up
  apply Up.both (upBelow M (E+1) (p+1) 0)
  apply Up.all (Up.guard (atom M 0 1) l)
  exact fun _ t _ m _ n => t _ (m 0) _ (not_imp.mp n).1

theorem upAnswer (M : ZFCModel.{0}) (E R x b r : Nat) :
    Up M (fun s => Answer M (s E) (s R) (s x) (s b) (s r)) := by
  unfold Answer
  apply Up.some
  exact (reads M (E+1) (r+1) 0 (b+1)).up.both (triple M (R+1) (r+1) (x+1) 0).up

theorem upExcept (M : ZFCModel.{0}) (E R a b r : Nat) :
    Up M (fun s => Except M (s E) (s R) (s a) (s b) (s r)) := by
  unfold Except
  apply Up.some
  apply Up.both (reads M (E+1) (r+1) 0 (a+1)).up
  apply Up.all₂
  · exact Up.guard (edge M (E+3) 1 (r+3))
      (Up.guard (reads M (E+3) 1 0 (b+3)) (triple M (R+3) 1 2 0).up)
  intro _ t _ m _ _ n
  obtain ⟨e,k⟩ := not_imp.mp n
  exact ⟨(entry_inside t (m (E+1)) e).1,read_inside t (m (b+1)) (not_imp.mp k).1⟩

end IU13B1.Sparse
