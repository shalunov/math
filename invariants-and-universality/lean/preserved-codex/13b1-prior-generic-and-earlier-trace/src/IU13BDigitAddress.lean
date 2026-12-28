import IU13BDigitWord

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

open IU13B1.Large.Lift

def Ticks (M : ZFCModel.{0}) (o : M.obj) :=
  Downward M o ∧ (∃ z, z = M.empty ∧ M.mem z o) ∧
    ∀ n, M.mem n o → ∃ m, m = M.succ n ∧ M.mem m o

theorem only (h : Ticks M o) : o = M.omega := by
  obtain ⟨a,⟨_,rfl,z⟩,e⟩ := h
  have g : M.sub M.omega o := by
    apply M.induct (M.env o) (fun s => M.mem (s 0) (s 1)) (by int16410) z
    intro n _ k
    obtain ⟨_,rfl,r⟩ := e n k
    exact r
  exact M.laws.ext _ _ fun _ => ⟨thin a _,g _⟩

theorem upTicks (M : ZFCModel.{0}) (o : Nat) :
    Up M (fun s => Ticks M (s o)) := by
  unfold Ticks
  apply Up.both (Sparse.down M o)
  apply Up.both
  · apply Up.some
    exact (isZero M 0).both (atom M 0 (o+1)).up
  apply Up.all
  · apply Up.guard (atom M 0 (o+1))
    apply Up.some
    exact (isNext M 0 1).both (atom M 0 (o+2)).up
  exact fun _ tr _ m _ k => tr _ (m o) _ (not_imp.mp k).1

theorem upMap (M : ZFCModel.{0}) (d o C : Nat) :
    Up M (fun s => M.Map (s d) (s o) (s C)) := by
  have q : Up M (fun s => GraphMap M (s d) (s o) (s C)) := by
    unfold GraphMap
    apply Up.both
    · apply Up.all
      · apply Up.guard (atom M 0 (d+1))
        apply Up.some
        apply Up.both (atom M 0 (o+2)).up
        apply Up.some
        exact (atom M 0 (C+3)).up.both (orderedEq M 2 1 0).up
      exact fun _ tr _ m _ k => tr _ (m d) _ (not_imp.mp k).1
    apply Up.all
    · apply Up.guard (atom M 0 (o+1))
      apply Up.some
      apply Up.both (atom M 0 (C+2)).up
      apply Up.both (edge M (d+2) 1 0).up
      apply Up.all
      · exact Up.guard (atom M 0 (C+3)) (Up.guard (edge M (d+3) 2 0) (equalUp M 0 1))
      exact fun _ tr _ m _ k => tr _ (m (C+2)) _ (not_imp.mp k).1
    exact fun _ tr _ m _ k => tr _ (m o) _ (not_imp.mp k).1
  exact q.congr fun _ => graph_map

end IU13B1.Digit
