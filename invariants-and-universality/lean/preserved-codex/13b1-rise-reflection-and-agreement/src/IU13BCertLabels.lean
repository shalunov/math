import IU13BCertRelations

namespace IU13B.ModelBT.Wadge.Projective.Short.Certificate
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (L : Presentation P) {G : Set M.obj} (g : Generic P G)
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 2200000


theorem upLabels (M : ZFCModel.{0}) (C T : Nat) :
    Up M (fun s => Labels M (s C) (s T)) := by
  unfold Labels
  apply Up.all₂
  · apply Up.guard (edge M (T+2) 1 0)
    apply Up.both
    · apply Up.all
      · apply Up.guard (atom M 0 2)
        apply Up.some
        apply Up.both (edge M (T+4) 1 0).up
        apply Up.all
        · exact Up.guard (atom M 0 (C+5)) (edge M 3 1 0).up
        exact fun _ t _ m _ n => t _ (m (C+4)) _ (not_imp.mp n).1
      exact fun _ t _ m _ n => t _ (m 1) _ (not_imp.mp n).1
    apply Up.all₂
    · apply Up.guard (edge M 2 1 0)
      apply Up.some
      exact (atom M 0 4).up.both (edge M (T+5) 0 2).up
    exact fun _ t _ m _ _ n => entry_inside t (m 0) (not_imp.mp n).1
  exact fun _ t _ m _ _ n => entry_inside t (m T) (not_imp.mp n).1

theorem upCheck (M : ZFCModel.{0}) (C x u : Nat) :
    Up M (fun s => Checked M (s C) (s x) (s u)) := by
  unfold Checked
  apply Up.some
  exact (upLabels M (C+1) 0).both (edge M 0 (x+1) (u+1)).up

theorem upPair (M : ZFCModel.{0}) (z p x y : Nat) :
    Up M (fun s => s z = rawPairName M (s p) (s x) (s y)) := by
  have c : Up M (fun s => ∃ a b, a = M.ordered (s x) (s p) ∧
      b = M.ordered (s y) (s p) ∧ s z = M.pair a b) := by
    apply Up.some
    apply Up.some
    exact (orderedEq M 1 (x+2) (p+2)).up.both ((orderedEq M 0 (y+2) (p+2)).up.both
      (pairEq M (z+2) 1 0).up)
  exact c.congr fun _ => ⟨fun ⟨_,_,rfl,rfl,e⟩ => e,fun e => ⟨_,_,rfl,rfl,e⟩⟩

theorem upOrdered (M : ZFCModel.{0}) (z p x y : Nat) :
    Up M (fun s => s z = rawOrderedName M (s p) (s x) (s y)) := by
  have c : Up M (fun s => ∃ a b, a = rawPairName M (s p) (s x) (s x) ∧
      b = rawPairName M (s p) (s x) (s y) ∧ s z = rawPairName M (s p) a b) := by
    apply Up.some
    apply Up.some
    exact (upPair M 1 (p+2) (x+2) (x+2)).both ((upPair M 0 (p+2) (x+2) (y+2)).both
      (upPair M (z+2) (p+2) 1 0))
  exact c.congr fun _ => ⟨fun ⟨_,_,rfl,rfl,e⟩ => e,fun e => ⟨_,_,rfl,rfl,e⟩⟩

theorem upVerdict (M : ZFCModel.{0}) (yes : Bool) (E p x y : Nat) :
    Up M (fun s => Verdict M yes (s E) (s p) (s x) (s y)) := by
  cases yes
  · exact upOmits M E p x y
  exact upBelongs M E p x y

theorem upRecord (M : ZFCModel.{0}) (yes : Bool) (C E r K f U b x y t : Nat) :
    Up M (fun s => Record M yes (s C) (s E) (s r) (s K) (s f) (s U) (s b) (s x) (s y) (s t)) := by
  unfold Record
  apply Up.some
  apply Up.some
  apply Up.some
  apply Up.some
  apply Up.some
  apply Up.both (upCheck M (C+5) (x+5) 4)
  apply Up.both (upCheck M (C+5) (y+5) 3)
  apply Up.both (atom M (t+5) (C+5)).up
  apply Up.both (edge M (E+5) (t+5) 2).up
  apply Up.both (upOrdered M 1 2 4 3)
  apply Up.both (upOrdered M 0 2 (b+5) 4)
  apply Up.both (upBelongs M (E+5) (t+5) (r+5) (K+5))
  exact (upBelongs M (E+5) (t+5) 1 (f+5)).both (upVerdict M yes (E+5) (t+5) 0 (U+5))

end IU13B.ModelBT.Wadge.Projective.Short.Certificate
