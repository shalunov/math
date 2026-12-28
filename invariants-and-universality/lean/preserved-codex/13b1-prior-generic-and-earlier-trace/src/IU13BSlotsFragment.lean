import IU13BMatchedMaster

namespace IU13B1.Slots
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

open IU13B1.PrefixFilter
variable {L O ρ η μ : M.obj}




/-- One fixed finite list of candidate tests, independent of the names,
the sign, the real pair, and the chosen extension. -/
def Checks (M : ZFCModel.{0}) (T C E d : M.obj) :=
  let l := stages M
  FragmentFor M T C E d l.choose l.choose_spec.choose l.choose_spec.choose_spec.choose ∧
    Satisfies M T (separation (quotient_separation M).choose) ∧
    Satisfies M T (separation (image_separation M).choose)

theorem process (c : Checks M T C E d) (tr : M.isTrans T)
    (hc : M.mem C T) (he : M.mem E T) (hd : M.mem d T) (hd' : M.mem d M.omegaTwo)
    (hs : M.mem S T) (hr : M.mem R T) (hp : M.mem π T)
    (hu : M.mem U T) (hh : M.mem H T) (hl : M.mem L T) (o : Ordered M C E) :
    Stretch.Closed M T C E S R π ∧ Images M T S U H L ∧
      ∀ (N : ZFCModel.{0}) (ι : Inclusion M N) I Z, Visible ι I Z →
        Induced M T C E Z → Coherent ι T C E d Z :=
  ⟨(quotient_separation M).choose_spec _ tr c.2.1 _ _ _ _ _ hc he hs hr hp,
    (image_separation M).choose_spec _ tr c.2.2 _ _ _ _ hs hu hh hl,
    (stages M).choose_spec.choose_spec.choose_spec.2 _ _ _ _ tr hc he hd hd' o c.1⟩

end IU13B1.Slots
