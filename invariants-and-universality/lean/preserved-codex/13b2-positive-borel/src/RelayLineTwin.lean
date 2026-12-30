import RelayLineFill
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

theorem fillGaps.adjacent (h : fillGaps V A f p F) (a : V.mem x (C V)) (b : V.mem y (C V))
    (d : COpen V A) (n : bitNext V V.omega x y) :
    twinBit V V.omega (V.app F x) (V.app F y) := by
  by_cases z : ∃ k, gap V V.omega (C V) A x k ∧ MatchesWord V x y k
  · obtain ⟨k,m,t⟩ := z
    obtain ⟨u,v,e,g,s⟩ := borders.make V x m.1
    obtain ⟨w,c⟩ := stride.exists m.1
    obtain ⟨i,r,l,q⟩ := onCell.read h.boundary.map c e g s (h.useCell _ _ a m)
    obtain ⟨j,o,r',q'⟩ := onCell.read h.boundary.map c e g (s.move t)
      (h.useCell _ _ b (m.constant t))
    exact q.adjacent q' r o (h.map.2 _ a).1 (h.map.2 _ b).1 (strips.next c l r' t n)
  apply Or.inl
  have left : V.app F x = V.app p x := h.edge a
    (fun k i => .inr (n.fork i.1 (fun t => z ⟨k,i,t⟩)).1) d
  have right : V.app F y = V.app p y := h.edge b
    (fun k i => .inl (n.fork i.1 (fun t => z ⟨k,i.constant (bits_symm t),t⟩)).2) d
  exact left.trans ((h.boundary.common _ _ a b n).trans right.symm)

theorem fillGaps.respects (h : fillGaps V A f p F) (a : V.mem x (C V)) (b : V.mem y (C V))
    (d : COpen V A) (u : binaryInterval V X g) (e : V.app g x = V.app g y) :
    V.app g (V.app F x) = V.app g (V.app F y) := by
  rcases (u.fiber a b).mp e with rfl|s|s
  · rfl
  · exact (u.fiber (h.map.2 _ a).1 (h.map.2 _ b).1).mpr (h.adjacent a b d s)
  exact ((u.fiber (h.map.2 _ b).1 (h.map.2 _ a).1).mpr (h.adjacent b a d s)).symm

def localWords (V : ZFCModel.{0}) (f : V.obj) :=
  ∀ x, V.mem x (C V) → ∀ n, V.mem n V.omega → ∃ k, V.mem k V.omega ∧ ∀ y, V.mem y (C V) →
    MatchesWord V x y k → MatchesWord V (V.app f x) (V.app f y) n

theorem fillGaps.inside (h : fillGaps V A f p F) (a : V.mem x (C V))
    (m : gap V V.omega (C V) A x k) (n₁ : V.mem n V.omega) :
    ∃ j, V.mem j V.omega ∧ ∀ y, V.mem y (C V) → MatchesWord V x y j →
      MatchesWord V (V.app F x) (V.app F y) n := by
  obtain ⟨u,v,e,g,s⟩ := borders.make V x m.1
  obtain ⟨w,c⟩ := stride.exists m.1
  obtain ⟨j,o,t,t'⟩ := InternalTree.larger m.1 (c.map.2 _ n₁).1
  refine ⟨j,o,?_⟩
  intro y b z
  have p' := InternalTree.shrink z t
  obtain ⟨_,r,l,q⟩ := onCell.read h.boundary.map c e g s (h.useCell _ _ a m)
  obtain ⟨_,r',l',q'⟩ := onCell.read h.boundary.map c e g (s.move p')
    (h.useCell _ _ b (m.constant p'))
  exact q.prefix q' r r' (h.map.2 _ a).1 (h.map.2 _ b).1 n₁
    (strips.prefix c l l' n₁ (InternalTree.shrink z t'))

end IU13B2.Dyadic.InternalTree.Loom
