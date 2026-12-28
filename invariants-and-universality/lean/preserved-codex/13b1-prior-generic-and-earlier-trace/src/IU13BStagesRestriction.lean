import IU13BBeyondActual

namespace IU13B1.PrefixFilter
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 3500000
open IU16410.ZFCModel.Bank13B2
variable {N : ZFCModel.{0}} {ι : Inclusion M N} {G Z : Set M.obj} {I : N.obj}
open Cross InternalTree.Construction InternalTree InternalTree.Reading InternalTree.SyntaxAll
open IU13B1.Sparse IU13B1.Motion
variable {yes : Bool} {θ : Formula} {π τ σ δ : M.obj}

open IU13B1.Stretch
variable {π₀ E₀ S₀ J : M.obj}


structure Restriction (M : ZFCModel.{0}) (C E a S R π : M.obj) : Prop where
  cut : Cut M C a S
  projection : Stretch.Projection M C E S R π
  edges : ∀ p q, M.mem p S → M.mem q S → (M.atPair R p q ↔ M.atPair E p q)
  initial : ∀ p, M.mem p C → Bank13B2.Prefix M p a (M.app π p)
  weaker : ∀ p, M.mem p C → M.atPair E p (M.app π p)
  strongest : ∀ p, M.mem p C → ∀ q, M.mem q S → M.atPair E p q → M.atPair E (M.app π p) q

theorem select_prefix (law : Projections M C E) (ha : M.mem a M.omegaTwo)
    (s₀ : Cut M C a S) :
    ∃ π, M.Map π C S ∧ ∀ p, M.mem p C → Bank13B2.Prefix M p a (M.app π p) := by
  obtain ⟨_,r'⟩ := M.relate C S (M.env a)
    (fun s => Bank13B2.Prefix M (s 0) (s 2) (s 1)) (by unfold Bank13B2.Prefix; int16410)
  change M.Rel _ _ _ (fun p q => Bank13B2.Prefix M p a q) at r'
  apply select r'
  intro p hp
  obtain ⟨q,hq⟩ := prefix_exists M p a
  exact ⟨q,(s₀ _).mpr ⟨(law.restrict a ha p q hp hq).1,prefix_early hq⟩,hq⟩

end IU13B1.PrefixFilter
