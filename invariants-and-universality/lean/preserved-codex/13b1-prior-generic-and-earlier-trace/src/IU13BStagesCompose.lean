import IU13BStagesRise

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

variable (h : Restriction M C E a S R π) (z : Induced M T C E Z)

include h z in
theorem nested (h₀ : Restriction M C E b S₀ E₀ π₀) (ab : M.sub a b) :
    (∀ p, M.mem p C → M.app π (M.app π₀ p) = M.app π p) ∧
    Motion.View M S (Motion.View M S₀ Z) = Motion.View M S Z ∧
    Stretch.Image M R π (Motion.View M S₀ Z) (Motion.View M S Z) := by
  have sub' : M.sub S S₀ := cut_inside h.cut h₀.cut ab
  refine ⟨?_,?_,?_⟩
  · intro p hp
    have pr := h₀.initial p hp
    have a' := (Bank13B2.shorten pr ab).mp (h.initial _ ((h₀.cut _).mp (h₀.projection.map.2 _ hp).1).1)
    exact M.laws.ext _ _ fun x => (a' x).trans (h.initial _ hp x).symm
  · ext p
    exact ⟨fun v' => ⟨v'.1,v'.2.2⟩,fun v' => ⟨v'.1,sub' _ v'.1,v'.2⟩⟩
  intro s
  constructor
  · rintro ⟨hs,i'⟩
    exact ⟨s,⟨sub' _ hs,i'⟩,(h.edges _ _ (projected h z s i').1 hs).mpr
      (h.strongest _ (z.valid _ i') _ hs (h.projection.above.1 _ (z.valid _ i')))⟩
  rintro ⟨p,hp,e'⟩
  exact (trace_exact h z _).mpr ⟨_,hp.2,e'⟩

end IU13B1.PrefixFilter
