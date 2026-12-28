import IU13BDigitAddress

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

def Table (M : ZFCModel.{0}) (o C d R j : M.obj) :=
  ∃ B, Labels M C B ∧ (∀ i, M.mem i o → ∃ z, M.atPair B i z) ∧
  (∀ z p, M.atPair j z p → M.mem p C → ∃ i n, M.mem i o ∧ M.mem n o ∧
     M.atPair d n p ∧ M.atPair R i n ∧ M.atPair B i z) ∧
   ∀ i n, M.mem i o → M.mem n o → M.atPair R i n →
     ∀ p z, M.atPair d n p → M.atPair B i z → M.mem p C → M.atPair j z p

theorem upTable (M : ZFCModel.{0}) (o C d R j : Nat) :
    Up M (fun s => Table M (s o) (s C) (s d) (s R) (s j)) := by
  unfold Table
  apply Up.some
  apply Up.both (upLabels M (C+1) 0)
  apply Up.both
  · apply Up.all
    · apply Up.guard (atom M 0 (o+2))
      apply Up.some
      exact (edge M 2 1 0).up
    exact fun _ tr _ m _ k => tr _ (m (o+1)) _ (not_imp.mp k).1
  apply Up.both
  · apply Up.all₂
    · apply Up.guard (edge M (j+3) 1 0)
      apply Up.guard (atom M 0 (C+3))
      apply Up.some
      apply Up.some
      exact (atom M 1 (o+5)).up.both ((atom M 0 (o+5)).up.both
        ((edge M (d+5) 0 2).up.both ((edge M (R+5) 1 0).up.both (edge M 4 1 3).up)))
    exact fun _ tr _ m _ _ k => entry_inside tr (m (j+1)) (not_imp.mp k).1
  apply Up.all₂
  · apply Up.guard (atom M 1 (o+3))
    apply Up.guard (atom M 0 (o+3))
    apply Up.guard (edge M (R+3) 1 0)
    apply Up.all₂
    · exact Up.guard (edge M (d+5) 2 1) (Up.guard (edge M 4 3 0)
        (Up.guard (atom M 1 (C+5)) (edge M (j+5) 0 1).up))
    intro T tr s m p z k
    obtain ⟨a,k⟩ := not_imp.mp k
    exact ⟨(entry_inside tr (m (d+3)) a).2,(entry_inside tr (m 2) (not_imp.mp k).1).2⟩
  intro T tr s m i n k
  obtain ⟨a,k⟩ := not_imp.mp k
  exact ⟨tr _ (m (o+1)) _ a,tr _ (m (o+1)) _ (not_imp.mp k).1⟩

end IU13B1.Digit
