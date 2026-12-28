import IU13BCertAtoms

namespace IU13B.ModelBT.Wadge.Projective.Short.Certificate
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (L : Presentation P) {G : Set M.obj} (g : Generic P G)
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 2200000


theorem triple (M : ZFCModel.{0}) (T p a b : Nat) :
    Absolute M (fun s => Row M (s T) (s p) (s a) (s b)) := by
  have d : Absolute M (fun s => ∃ x, M.atPair (s T) (s p) x ∧ x = M.ordered (s a) (s b)) := by
    apply Absolute.some ((edge M (T+1) (p+1) 0).both (orderedEq M 0 (a+1) (b+1)))
    exact fun _ t _ m _ e => (entry_inside t (m T) e.1).2
  exact d.congr fun _ => ⟨fun ⟨_,h,rfl⟩ => h,fun h => ⟨_,h,rfl⟩⟩

theorem reads (M : ZFCModel.{0}) (E p a x : Nat) :
    Absolute M (fun s => IU11121.Extension.Reads M (s E) (s p) (s a) (s x)) := by
  unfold IU11121.Extension.Reads
  apply Absolute.some ((edge M (E+1) (p+1) 0).both (edge M (x+1) (a+1) 0))
  exact fun _ t _ m _ e => (entry_inside t (m E) e.1).2

theorem upStep (M : ZFCModel.{0}) (E T p a b : Nat) :
    Up M (fun s => Step M (s E) (s T) (s p) (s a) (s b)) := by
  unfold Step
  apply Up.all₂
  · apply Up.guard (edge M (E+2) 1 (p+2))
    apply Up.guard (reads M (E+2) 1 0 (a+2))
    apply Up.some
    apply Up.some
    exact (edge M (E+4) 1 3).up.both ((reads M (E+4) 1 0 (b+4)).up.both
      (triple M (T+4) 1 2 0).up)
  intro _ t _ m q x n
  obtain ⟨e,k⟩ := not_imp.mp n
  exact ⟨(entry_inside t (m E) e).1,read_inside t (m a) (not_imp.mp k).1⟩

theorem upBisim (M : ZFCModel.{0}) (E p a b : Nat) :
    Up M (fun s => Bisim M (s E) (s p) (s a) (s b)) := by
  unfold Bisim
  apply Up.some
  apply Up.both (triple M 0 (p+1) (a+1) (b+1)).up
  apply Up.all₃
  · exact Up.guard (edge M (E+4) 2 2) (Up.guard (triple M 3 2 1 0)
      ((upStep M (E+4) 3 2 1 0).both (upStep M (E+4) 3 2 0 1)))
  exact fun _ t _ m _ _ _ n => row_inside t (m 0) (not_imp.mp (not_imp.mp n).2).1

theorem upBelongs (M : ZFCModel.{0}) (E p a b : Nat) :
    Up M (fun s => Belongs M (s E) (s p) (s a) (s b)) := by
  unfold Belongs
  apply Up.some
  exact (reads M (E+1) (p+1) 0 (b+1)).up.both (upBisim M (E+1) (p+1) (a+1) 0)

theorem upDifference (M : ZFCModel.{0}) (E T p a b : Nat) :
    Up M (fun s => Difference M (s E) (s T) (s p) (s a) (s b)) := by
  unfold Difference
  apply Up.some
  apply Up.some
  apply Up.both (edge M (E+2) 1 (p+2)).up
  apply Up.both (reads M (E+2) 1 0 (a+2)).up
  apply Up.all₂
  · exact Up.guard (edge M (E+4) 1 3)
      (Up.guard (reads M (E+4) 1 0 (b+4)) (triple M (T+4) 1 2 0).up)
  intro _ t _ m q x n
  obtain ⟨e,k⟩ := not_imp.mp n
  exact ⟨(entry_inside t (m (E+2)) e).1,read_inside t (m (b+2)) (not_imp.mp k).1⟩

theorem upSeparates (M : ZFCModel.{0}) (E T : Nat) :
    Up M (fun s => Separates M (s E) (s T)) := by
  unfold Separates
  apply Up.all₃
  · apply Up.guard (edge M (E+3) 2 2)
    apply Up.guard (triple M (T+3) 2 1 0)
    apply Up.all
    · exact Up.guard (edge M (E+4) 0 3) ((upDifference M (E+4) (T+4) 0 2 1).either
        (upDifference M (E+4) (T+4) 0 1 2))
    exact fun _ t _ m _ n => (entry_inside t (m (E+3)) (not_imp.mp n).1).1
  exact fun _ t _ m _ _ _ n => row_inside t (m T) (not_imp.mp (not_imp.mp n).2).1

theorem upOmits (M : ZFCModel.{0}) (E p a b : Nat) :
    Up M (fun s => Omits M (s E) (s p) (s a) (s b)) := by
  unfold Omits
  apply Up.some
  apply Up.both (upSeparates M (E+1) 0)
  apply Up.all₂
  · exact Up.guard (edge M (E+3) 1 (p+3))
      (Up.guard (reads M (E+3) 1 0 (b+3)) (triple M 2 1 (a+3) 0).up)
  intro _ t _ m q x n
  obtain ⟨e,k⟩ := not_imp.mp n
  exact ⟨(entry_inside t (m (E+1)) e).1,read_inside t (m (b+1)) (not_imp.mp k).1⟩

end IU13B.ModelBT.Wadge.Projective.Short.Certificate
