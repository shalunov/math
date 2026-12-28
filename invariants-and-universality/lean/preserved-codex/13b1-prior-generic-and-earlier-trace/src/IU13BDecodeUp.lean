import IU13BDecodeAddress

namespace IU13B1.Decode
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
open IU13B1.Motion IU13B1.Supports IU13B1.TraceName
variable {L : Presentation P} {a₀ e₀ p₀ z₁ u₀ v₀ x₀ b₀ : M.obj} {yes : Bool} {θ : Formula}
open IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree
variable {b' t' : N.obj}
variable {Q c₀ S₀ L₀ D₀ Q₀ H₀ F₀ P₀ K₀ A₀ : M.obj} {φ ψ : Formula}
variable {l₀ : List Formula} {params : List M.obj}
open InternalTree.SyntaxAll IU13B1.Tail
variable {J P₁ L₁ T₁ D₁ : M.obj}
open IU13B1.Digit IU13B2.Dyadic.InternalTree.Construction
variable {u₁ u₂ u₃ u₄ u₅ u₆ w₁ w₂ w₃ π₁ v₁ v₂ v₃ a₁ d₁ d₂ e₁ e₂ j₁ j₂ b₁ b₂ : M.obj}
variable {Z : M.obj}
variable {u' t₀ f' U' T' E' C' K' Q' a' b₀' l' : M.obj} {G' : Set M.obj}

open IU13B1.Guard IU13B1.Bound
variable {ξ : Formula}


theorem upShape (M : ZFCModel.{0}) (o h : Nat) :
    Up M (fun s => Shape M (s o) (s h)) := by
  unfold Shape
  apply Up.all
  · apply Up.guard (atom M 0 (h+1))
    iterate 4 apply Up.some
    exact (atom M 2 (o+5)).up.both ((atom M 1 (o+5)).up.both ((atom M 0 (o+5)).up.both
      ((orderedEq M 3 2 1).up.both (orderedEq M 4 3 0).up)))
  exact fun _ t _ m _ n => t _ (m h) _ (not_imp.mp n).1

theorem upAddress (M : ZFCModel.{0}) (o w h : Nat) :
    Up M (fun s => Address M (s o) (s w) (s h)) := by
  unfold Address
  apply Up.both (upShape M o h)
  iterate 3 apply Up.some
  apply Up.both (isZero M 2)
  apply Up.both (upSpin M 2 1)
  apply Up.both (upChart M (w+3) 0)
  apply Up.all₂
  · apply Up.guard (edge M 3 1 0)
    apply Up.guard (atom M 1 (o+5))
    apply Up.all
    · apply Up.guard (atom M 0 (o+6))
      exact (Up.guard (edge M (h+6) 1 0) (edge M 3 2 0).up).both
        (Up.guard (edge M 3 2 0) (edge M (h+6) 1 0).up)
    exact fun _ t _ m _ n => t _ (m (o+5)) _ (not_imp.mp n).1
  exact fun _ t _ m _ _ n => entry_inside t (m 1) (not_imp.mp n).1

end IU13B1.Decode
