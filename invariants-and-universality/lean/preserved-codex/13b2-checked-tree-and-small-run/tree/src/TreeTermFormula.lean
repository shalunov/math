import TreeFunction
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

variable {W : Stock V} {J B₀ : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}

open IU11121.Forcing IU11121.Extension IU11121.Forcing.Syntax
namespace SyntaxAll

theorem rowF (x i k a b : Nat) :
    Uniform (fun M s => Row M (s x) (s i) (s k) (s a) (s b)) := by
  apply change (P₀ := fun M s => ∃ r t, r = M.ordered (s a) (s b) ∧
    t = M.ordered (s k) r ∧ M.atPair (s x) (s i) t)
  · packetFO
  exact fun _ _ => ⟨by rintro ⟨_,_,rfl,rfl,h⟩; exact h,fun h => ⟨_,_,rfl,rfl,h⟩⟩

theorem tagF (x i k a b : Nat) :
    Uniform (fun M s => s x = tag M (s i) (s k) (s a) (s b)) := by
  apply change (P₀ := fun M s => ∃ r t, r = M.ordered (s a) (s b) ∧
    t = M.ordered (s k) r ∧ s x = M.ordered (s i) t)
  · packetFO
  exact fun _ _ => ⟨by rintro ⟨_,_,rfl,rfl,h⟩; exact h,fun h => ⟨_,_,rfl,rfl,h⟩⟩

theorem termF (o c x i k : Nat) :
    Uniform (fun M s => Term M (s o) (s c) (s x) (s i) (s k)) := by
  unfold Term MatchesWord
  repeat first | apply rowF | apply memF | apply eqF | apply subF | apply con | apply cond
               | apply notF | apply toF | apply exF | apply allF

theorem stemF (o c x : Nat) :
    Uniform (fun M s => Stem M (s o) (s c) (s x)) := by
  unfold Stem
  repeat first | apply termF | apply rowF | apply memF | apply con | apply toF | apply exF | apply allF

theorem outF (o c t i x v : Nat) :
    Uniform (fun M s => Out M (s o) (s c) (s t) (s i) (s x) (s v)) := by
  unfold Out MatchesWord
  repeat first | apply rowF | apply memF | apply cond | apply con | apply toF | apply exF | apply allF

theorem compareF (o c f x j y k : Nat) :
    Uniform (fun M s => Compare M (s o) (s c) (s f) (s x) (s j) (s y) (s k)) := by
  unfold Compare Tests Active MatchesWord
  repeat first | apply outF | apply memF | apply entryF | apply subF | apply con | apply cond
               | apply notF | apply toF | apply exF | apply allF

theorem stepF (o c x y : Nat) :
    Uniform (fun M s => StepBelow M (s o) (s c) (s x) (s y)) := by
  unfold StepBelow Edge
  repeat first | apply compareF | apply pairF | apply subF | apply con | apply exF

theorem validF (c o z p : Nat) :
    Uniform (fun M s => Good M (s c) (s o) (s z) (s p)) := by
  unfold Good Has Eventual
  repeat first | apply tailF | apply cardF | apply memF | apply eqF | apply pairF | apply entryF
               | apply con | apply cond | apply toF | apply exF | apply allF
end SyntaxAll

end IU13B2.Dyadic.InternalTree
