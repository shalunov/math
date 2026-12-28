import RelayPriorLocal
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

def readsRows (V : ZFCModel.{0}) (Y N : V.obj) (G : Set V.obj) :=
  projectedHit V N (segment V G Y)

def priorRows (V : ZFCModel.{0}) (A R Y Z : V.obj) (G : Set V.obj) :=
  {p | V.mem p A ∧ V.mem p R ∧ ∀ i N, V.atPair Z i N →
    ∀ x, Bank13B2.Prefix V p i x → x ∈ readsRows V Y N G}

def sealsRow (V : ZFCModel.{0}) (Y L N x t : V.obj) :=
  ∀ u, V.mem u Y → V.atPair L u t → ∃ r, V.mem r Y ∧ V.atPair L r u ∧
    ∃ y, V.mem y Y ∧ V.atPair N x y ∧ V.atPair L r y

def priorTest (V : ZFCModel.{0}) (R Y L Z p t : V.obj) :=
  V.mem p R ∧ ∀ i N, V.atPair Z i N → ∀ x, Bank13B2.Prefix V p i x → sealsRow V Y L N x t

theorem dSealsRow (V : ZFCModel.{0}) (Y L N x t : Nat) :
    V.D (fun s => sealsRow V (s Y) (s L) (s N) (s x) (s t)) := by
  unfold sealsRow
  int16410

theorem dPriorTest (V : ZFCModel.{0}) (R Y L Z p t : Nat) :
    V.D (fun s => priorTest V (s R) (s Y) (s L) (s Z) (s p) (s t)) := by
  unfold priorTest Bank13B2.Prefix sealsRow
  int16410

theorem prior_graph (V : ZFCModel.{0}) (A R Y L Z : V.obj) :
    ∃ N, V.Rel A Y N (priorTest V R Y L Z) :=
  V.relate A Y (push R (push Y (push L (V.env Z))))
    (fun r => priorTest V (r 2) (r 3) (r 4) (r 5) (r 0) (r 1)) (by apply dPriorTest)

theorem seals_read (o : OrderOn V Y L)
    (g : Generic (internalOrder o) (segment V G Y))
    (m : t ∈ segment V G Y) (v : sealsRow V Y L N x t) : x ∈ readsRows V Y N G := by
  obtain ⟨B,b⟩ := V.cut Y (push Y (push N (push x (V.env L))))
    (fun r => ∃ y, V.mem y (r 1) ∧ V.atPair (r 2) (r 3) y ∧ V.atPair (r 4) (r 0) y)
    (by int16410)
  obtain ⟨_,d,i|i⟩ := g.ground B
  · obtain ⟨_,_,n,l,k⟩ := (b _).mp i
    exact ⟨_,g.weaker _ d _ ⟨d.2,n,k⟩,l⟩
  obtain ⟨_,c,a,j⟩ := g.directed _ d _ m
  obtain ⟨_,q,h,z⟩ := v _ c.2 j.2.2
  exact (i _ (show IU11121.Forcing.Refines (internalOrder o) _ _ from
    ⟨q,d.2,o.transitive _ _ _ q c.2 d.2 h a.2.2⟩) ((b _).mpr ⟨q,z⟩)).elim

end IU13B2.Dyadic.InternalTree.Loom
