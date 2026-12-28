import RiseImage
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

def Request (M : ZFCModel.{0}) (u v s : M.obj) :=
  ∃ b y t z K, u = M.ordered b y ∧ v = M.ordered t z ∧ z = M.ordered s K ∧ M.sub b t

def DescribesRequest (φ : Formula) :=
  ∀ (M : ZFCModel.{0}) (e : Nat → M.obj), φ.holds M.mem e ↔ Request M (e 0) (e 1) (e 2)

theorem code_request : ∃ φ, DescribesRequest φ := by
  change Uniform (fun M s => Request M (s 0) (s 1) (s 2))
  unfold Request
  packetFO

variable {θ₀ : Formula}

def Offer (V : ZFCModel.{0}) (φ : Formula) (E a R D r w p x : V.obj) :=
  ∃ u v b, V.atPair r a u ∧ Located V a R R D x v b ∧ V.atPair E p b ∧
    Interpret V E (Arg V u v w) φ p

theorem dOffer (V : ZFCModel.{0}) (φ : Formula) (E a R D r w p x : Nat) :
    V.D (fun s => Offer V φ (s E) (s a) (s R) (s D) (s r) (s w) (s p) (s x)) := by
  unfold Offer
  repeat first | apply dLocated | apply dArg | apply ZFCModel.D.atPair
               | apply ZFCModel.D.both | apply ZFCModel.D.some

def Decides (V : ZFCModel.{0}) (φ : Formula) (Q E a R D r w X : V.obj) :=
  ∀ p, V.mem p X ↔ V.mem p Q ∧
    ((∃ x, Offer V φ E a R D r w p x) ∨
      ∀ t, V.atPair E t p → ¬ ∃ x, Offer V φ E a R D r w t x)

theorem dDecides (V : ZFCModel.{0}) (φ : Formula) (Q E a R D r w X : Nat) :
    V.D (fun s => Decides V φ (s Q) (s E) (s a) (s R) (s D) (s r) (s w) (s X)) := by
  unfold Decides
  repeat first | apply dOffer | apply ZFCModel.D.atPair | apply ZFCModel.D.atom
               | apply ZFCModel.D.both | apply ZFCModel.D.some | apply ZFCModel.D.every
               | apply ZFCModel.D.neg | apply ZFCModel.D.imp | apply ZFCModel.D.either
               | apply ZFCModel.D.iff

def Agency (V : ZFCModel.{0}) (φ : Formula) (Q E a R A : V.obj) :=
  ∀ D r w, V.mem D A → V.mem r A → V.mem w A →
    (∃ X, V.mem X A ∧ Decides V φ Q E a R D r w X) ∧
    ∀ p, V.mem p A → (∃ x, Offer V φ E a R D r w p x) →
      ∃ x, V.mem x A ∧ Offer V φ E a R D r w p x

end IU13B2.Dyadic.InternalTree.Rise
