import RiseSuccessor
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

open SyntaxAll
variable {φ₀ ψ₀ θ₀ : Formula} {Ω o : V.obj}


theorem preF (p a x : Nat) :
    Uniform (fun M s => Bank13B2.Prefix M (s p) (s a) (s x)) := by
  unfold Bank13B2.Prefix
  packetFO

theorem denseF (P L X : Nat) :
    Uniform (fun M s => DenseOn M (s P) (s L) (s X)) := by
  unfold DenseOn
  packetFO

theorem masterF (P L A p : Nat) :
    Uniform (fun M s => Reading.Master M (s P) (s L) (s A) (s p)) := by
  unfold Reading.Master Bank13B2.common DenseOn
  packetFO

theorem liftF (Q R L a A : Nat) :
    Uniform (fun M s => Lift M (s Q) (s R) (s L) (s a) (s A)) := by
  unfold Lift
  repeat first | apply masterF | apply preF | apply entryF | apply memF | apply toF | apply exF
               | apply con | apply allF

theorem locatedF (a R A D x v r : Nat) :
    Uniform (fun M s => Located M (s a) (s R) (s A) (s D) (s x) (s v) (s r)) := by
  unfold Located Bank13B2.Prefix
  packetFO

theorem offerF (φ : Formula) (E a R D r w p x : Nat) :
    Uniform (fun M s => Offer M φ (s E) (s a) (s R) (s D) (s r) (s w) (s p) (s x)) := by
  unfold Offer
  repeat first | apply locatedF | apply argF | apply entryF | apply con | apply exF

theorem decidesF (φ : Formula) (Q E a R D r w X : Nat) :
    Uniform (fun M s => Decides M φ (s Q) (s E) (s a) (s R) (s D) (s r) (s w) (s X)) := by
  unfold Decides
  repeat first | apply offerF | apply entryF | apply memF | apply con | apply dis | apply SyntaxAll.cond
               | apply notF | apply toF | apply allF | apply exF

theorem agencyF (φ : Formula) (Q E a R A : Nat) :
    Uniform (fun M s => Agency M φ (s Q) (s E) (s a) (s R) (s A)) := by
  unfold Agency
  repeat first | apply decidesF | apply offerF | apply memF | apply con | apply toF | apply allF
               | apply exF

theorem launchF (Q R a A : Nat) :
    Uniform (fun M s => Launch M (s Q) (s R) (s a) (s A)) := by
  unfold Launch
  repeat first | apply preF | apply memF | apply entryF | apply SyntaxAll.cond | apply con | apply toF
               | apply allF | apply exF

end IU13B2.Dyadic.InternalTree.Rise
