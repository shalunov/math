import RiseRaw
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

open Construction

def Restricted (V : ZFCModel.{0}) (L Q E : V.obj) :=
  ∀ x y, V.atPair E x y ↔ V.mem x Q ∧ V.mem y Q ∧ V.atPair L x y

def Adapter (V : ZFCModel.{0}) (φ ψ : Formula) (o b Q E a T D : V.obj) :=
  ∃ N R X Y, Pool V φ Q E o b X N ∧ Pool V ψ Q E o b Y R ∧ Spec V Q E a N R T D

theorem specF (P E a N R T D : Nat) :
    Uniform (fun M s => Spec M (s P) (s E) (s a) (s N) (s R) (s T) (s D)) := by
  unfold Spec Construction.Row Kid SyntaxAll.test
  repeat first | apply lineF | apply argF | apply belongsF | apply memF | apply pairF
               | apply SyntaxAll.cond | apply con | apply exF | apply allF

theorem adapterF (φ ψ : Formula) (o b Q E a T D : Nat) :
    Uniform (fun M s => Adapter M φ ψ (s o) (s b) (s Q) (s E) (s a) (s T) (s D)) := by
  unfold Adapter
  repeat first | apply specF | apply poolF | apply con | apply exF

def TransferStep (V : ZFCModel.{0}) (φ ψ θ : Formula) (Ω o b : V.obj) :=
  ∀ P L T D, Schematic V Ω o P L T D → ∀ a t Q R E,
    V.mem a Ω → (∀ z, V.mem z t ↔ V.mem z a ∨ z = a) →
    Cut V P a Q → Cut V P t R → Restricted V L Q E →
    Adapter V φ ψ o b Q E a T D → ∀ A,
    V.AtMost A o → Agency V θ Q E a R A → Seed V o Q A → Launch V Q R a A → Lift V Q R L a A

theorem cutF (P a Q : Nat) : Uniform (fun M s => Cut M (s P) (s a) (s Q)) := by
  unfold Cut early support
  packetFO

theorem restrictF (L Q E : Nat) : Uniform (fun M s => Restricted M (s L) (s Q) (s E)) := by
  unfold Restricted
  packetFO

theorem transferF (φ ψ θ : Formula) :
    Uniform (fun M s => TransferStep M φ ψ θ (s 0) (s 1) (s 2)) := by
  unfold TransferStep
  repeat first | apply schematicF | apply cutF | apply restrictF | apply adapterF | apply cardF
               | apply agencyF | apply seedF | apply launchF | apply liftF | apply memF | apply eqF
               | apply SyntaxAll.cond | apply dis | apply toF | apply allF

end IU13B2.Dyadic.InternalTree.Rise
