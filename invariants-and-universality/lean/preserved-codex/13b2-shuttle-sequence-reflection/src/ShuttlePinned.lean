import ShuttleMarkedWorld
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

variable {Γ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}

def Choices (V : ZFCModel.{0}) (X R J F : V.obj) :=
  V.sub F X ∧ ∀ x, V.mem x F → ¬ V.mem x J ∧ ¬ ∃ y, V.mem y F ∧ V.atPair R x y

def CoversAt (V : ZFCModel.{0}) (R K F x : V.obj) :=
  V.mem x F ∨ (¬ V.mem x K ∧ ∃ y, V.mem y F ∧ V.atPair R x y)

def Solved (V : ZFCModel.{0}) (X R K J F : V.obj) :=
  Choices V X R J F ∧ ∀ x, V.mem x X → CoversAt V R K F x

def CheckedTo (V : ZFCModel.{0}) (X R K J f n F : V.obj) :=
  V.mem n V.omega ∧ Choices V X R J F ∧
    ∀ x i, V.mem x X → V.atPair f x i → V.mem i n → CoversAt V R K F x

def PinnedStep (V : ZFCModel.{0}) (p q : V.obj) :=
  ∃ n F m H, p = V.ordered n F ∧ q = V.ordered m H ∧
    (∀ i, V.mem i m ↔ V.mem i n ∨ i = n) ∧ V.sub F H

structure Pinned (V : ZFCModel.{0}) (X R K J f T L : V.obj) : Prop where
  seq : V.Map f X V.omega
  inj : V.InjOn f X
  nodes : ∀ p, V.mem p T ↔ ∃ n F, p = V.ordered n F ∧ CheckedTo V X R K J f n F
  steps : ∀ p q, V.mem p T → V.mem q T → (V.atPair L p q ↔ PinnedStep V p q)

end IU13B2.Dyadic.InternalTree.Loom
