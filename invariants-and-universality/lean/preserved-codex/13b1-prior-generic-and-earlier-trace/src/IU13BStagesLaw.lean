import IU13BStagesPrefix

namespace IU13B1.PrefixFilter
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f i j k m n p q r s t u v w x y : M.obj}
set_option maxHeartbeats 3500000
open IU16410.ZFCModel.Bank13B2
variable {N : ZFCModel.{0}} {ι : Inclusion M N} {G Z : Set M.obj} {I : N.obj}
open Cross InternalTree.Construction InternalTree InternalTree.Reading InternalTree.SyntaxAll
open IU13B1.Sparse IU13B1.Motion
variable {yes : Bool} {θ : Formula} {π τ σ δ : M.obj}

open IU13B1.Stretch
variable {π₀ E₀ S₀ J : M.obj}

open IU11121.Forcing.Syntax IU13B.ModelBT.Wadge.Projective.Candidate


def Rules (M : ZFCModel.{0}) (C E d : M.obj) :=
  ∀ p, M.mem p C →
    (∀ t, M.mem t p → ∃ x v, t = M.ordered x v ∧ M.mem x d) ∧
    ∀ a, M.mem a d → ∃ q, M.mem q C ∧ Bank13B2.Prefix M p a q ∧ M.atPair E p q ∧
      (∀ u, M.mem u C → early M u a → M.atPair E p u → M.atPair E q u) ∧
       ∀ u, M.mem u C → early M u a → M.atPair E u q → Bank13B2.common M C E p u

theorem rules_formula (M : ZFCModel.{0}) (C E d : Nat) :
    Up M (fun s => Rules M (s C) (s E) (s d)) := by
  unfold Rules Bank13B2.common
  apply bounded_guard
  apply Up.both
  · apply bounded_guard
    apply Up.some
    apply Up.some
    exact (orderedEq M 2 1 0).up.both (atom M 1 (d+4)).up
  apply bounded_guard
  apply Up.some
  apply Up.both (atom M 0 (C+3)).up
  apply Up.both (up_prefix M 2 1 0)
  apply Up.both (edge M (E+3) 2 0).up
  apply Up.both
  · apply bounded_guard
    exact Up.guard (abs_early M 0 2) (Up.guard (edge M (E+4) 3 0) (edge M (E+4) 1 0).up)
  apply bounded_guard
  apply Up.guard (abs_early M 0 2)
  apply Up.guard (edge M (E+4) 0 1)
  apply Up.some
  exact (atom M 0 (C+5)).up.both ((edge M (E+5) 0 4).up.both (edge M (E+5) 0 1).up)

end IU13B1.PrefixFilter
