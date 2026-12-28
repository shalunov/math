import RelayFallenNamesExtract
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

def decidedSign (V : ZFCModel.{0}) (l : List Formula) (π z a b x y : V.obj) (β : Prop) :=
  (pairReal V π a x y ∧ (pairReal V π b x y ↔ β)) ∨
    (¬pairReal V π a x y ∧ uniformDigits V (decidingLaws l) π z x y β)

def decidedGraph (V : ZFCModel.{0}) (A : V.obj) (l : List Formula) :=
  ∃ π z a b, Grid V π ∧ V.mem z (C V) ∧ V.mem a (C V) ∧ V.mem b (C V) ∧
    ∀ x y, V.mem x (C V) → V.mem y (C V) → ∀ β : Prop,
      (V.atPair A x y ↔ β) ↔ decidedSign V l π z a b x y β

def conflictingDecisions (M : Presentation O) (r : GraphReader V)
    (A : V.obj) (l : List Formula) (π z a : V.obj) :=
  ∃ x y, V.mem x (C V) ∧ V.mem y (C V) ∧ ¬ pairReal V π a x y ∧
    ∃ β : Prop, ¬ (V.atPair A x y ↔ β) ∧ (V.atPair A x y ↔ ¬ β) ∧
      ¬ codedPossible M r π z x y β ∧ codedPossible M r π z x y (¬ β) ∧
      uniformDigits V (decidingLaws l) π z x y β ∧ liftedDecision V l π z x y β ∧
      uniformDigits V (decidingLaws l) π z x y (¬ β) ∧ liftedDecision V l π z x y (¬ β) ∧
      ∀ j, readSide M (probes V r π z x y) j → liftedDecision V j π z x y (¬ β)

def simultaneousDecisions (M : Presentation O) (r : GraphReader V) (A : V.obj) :=
  ∃ π z a b, Grid V π ∧ V.mem z (C V) ∧ V.mem a (C V) ∧ V.mem b (C V) ∧
    (∀ x y, V.mem x (C V) → V.mem y (C V) → ∀ β : Prop,
      ((V.atPair A x y ↔ β) ↔ markedPossible M r π z a b x y β)) ∧
    ∀ l, testsAt M r π z l →
      (∀ x y, V.mem x (C V) → V.mem y (C V) → ∀ β : Prop, (V.atPair A x y ↔ β) →
        decidedSign V l π z a b x y β) ∧
      (decidedGraph V A l ∨ conflictingDecisions M r A l π z a)

end IU13B2.Dyadic.InternalTree.Loom
