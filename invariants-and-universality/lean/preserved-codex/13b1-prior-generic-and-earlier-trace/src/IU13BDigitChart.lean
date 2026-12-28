import IU13BDigitCover

namespace IU13B1.Digit
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
open IU13B1.Sparse IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective.Candidate
open IU11121.Forcing.Syntax
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 4000000
variable {N : ZFCModel.{0}} {ι : Inclusion M N} {G : Set M.obj} {I : N.obj}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ l g o z₀ : M.obj}

theorem equalUp (M : ZFCModel.{0}) (i j : Nat) :
    Up M (fun s => s i = s j) :=
  ⟨.eq i j,fun _ => Iff.rfl,fun _ _ _ _ h => h⟩

theorem upStep (M : ZFCModel.{0}) (z i j q : Nat) :
    Up M (fun s => Step M (s z) (s i) (s j) (s q)) := by
  unfold Step
  apply Up.either ((atom M i j).up.both (orderedEq M q j i).up)
  apply Up.either
  · apply Up.both (atom M j i).up
    apply Up.some
    exact (isNext M 0 (j+1)).both (orderedEq M (q+1) 0 (i+1)).up
  apply Up.both (equalUp M i j)
  apply Up.some
  exact (isNext M 0 (i+1)).both (orderedEq M (q+1) (z+1) 0).up

theorem upSpin (M : ZFCModel.{0}) (z u : Nat) :
    Up M (fun s => Spin M (s z) (s u)) := by
  unfold Spin
  apply Up.both
  · apply Up.some
    exact (orderedEq M 0 (z+1) (z+1)).up.both (edge M (u+1) (z+1) 0).up
  apply Up.all₂
  · apply Up.guard (edge M (u+2) 1 0)
    apply Up.some
    apply Up.some
    apply Up.some
    apply Up.some
    exact (orderedEq M 4 3 2).up.both ((isNext M 1 5).both
      ((upStep M (z+6) 3 2 0).both (edge M (u+6) 1 0).up))
  exact fun _ tr _ m _ _ n => entry_inside tr (m u) (not_imp.mp n).1

def Chart (M : ZFCModel.{0}) (w R : M.obj) :=
  ∃ z u, z = M.empty ∧ Spin M z u ∧ ∀ n p, M.atPair u n p →
    (M.mem n w → M.mem p R) ∧ (M.mem p R → M.mem n w)

theorem upChart (M : ZFCModel.{0}) (w R : Nat) :
    Up M (fun s => Chart M (s w) (s R)) := by
  unfold Chart
  apply Up.some
  apply Up.some
  apply Up.both (isZero M 1)
  apply Up.both (upSpin M 1 0)
  apply Up.all₂
  · apply Up.guard (edge M 2 1 0)
    exact (Up.guard (atom M 1 (w+4)) (atom M 0 (R+4)).up).both
      (Up.guard (atom M 0 (R+4)) (atom M 1 (w+4)).up)
  exact fun _ tr _ m _ _ n => entry_inside tr (m 0) (not_imp.mp n).1

end IU13B1.Digit
