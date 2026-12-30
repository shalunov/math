import RelayLineInner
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

structure bandClamp (V : ZFCModel.{0}) (Y b U f : V.obj) : Prop where
  map : V.Map f (C V) (C V)
  localBits : localWords V f
  into : ∀ x, V.mem x (C V) → V.mem (V.app b (V.app f x)) Y
  same : ∀ x, V.mem x (C V) → V.mem (V.app b x) U → V.app f x = x
  desc : ∀ x y, V.mem x (C V) → V.mem y (C V) → V.app b x = V.app b y →
    V.app b (V.app f x) = V.app b (V.app f y)

theorem bandClamp.make (h : lineModel V X b Y) (w : isBand V b Y k U) (m : V.mem k V.omega)
    (z : V.mem x U) : ∃ f, bandClamp V Y b U f := by
  have i := (w.isOpen h m).1 _ z
  have j := h.1.sub _ (h.sub _ i)
  obtain ⟨u,v,p⟩ := innerBounds.exists m
  have t := p.ordered j (w.mixed h j (by rw [h.fixed i]; exact z))
  obtain ⟨_,r⟩ := V.relate (C V) (C V) (push V.omega (push u (V.env v)))
    (fun s => clampBits V (s 2) (s 3) (s 4) (s 0) (s 1))
    (by unfold clampBits insideBits bitLess MatchesWord; int16410)
  change V.Rel (C V) (C V) _ (fun a y => clampBits V V.omega u v a y) at r
  obtain ⟨f,a,c⟩ := select r fun _ n => clampBits.exists V p.first p.last n
  have next (y z) (d : V.mem y (C V)) (e : V.mem z (C V)) (q : bitNext V V.omega y z) :
      V.app b (V.app f y) = V.app b (V.app f z) :=
    (h.1.fiber (a.2 _ d).1 (a.2 _ e).1).mpr
      ((c _ d).adjacent (c _ e) t d e (a.2 _ d).1 (a.2 _ e).1 q)
  refine ⟨f,a,?_,fun _ d => (h.inside (a.2 _ d).1).mpr (p.interior m ((c _ d).inside t)),
    fun _ d e => (c _ d).fixed (p.bounds _ (w.mixed h d e)),?_⟩
  · intro y d n e
    exact ⟨_,e,fun _ g r₀ => (c _ d).prefix (c _ g) t d g (a.2 _ d).1 (a.2 _ g).1 e r₀⟩
  intro y z d e q
  rcases (h.1.fiber d e).mp q with rfl|q'|q'
  · rfl
  · exact next _ _ d e q'
  exact (next _ _ e d q').symm

theorem localWords.join (p : localWords V f) (r : localWords V g)
    (m : V.Map f (C V) (C V)) (e : ∀ x, V.mem x (C V) → V.app F x = V.app g (V.app f x)) :
    localWords V F := by
  intro x a k n
  obtain ⟨i,t,u⟩ := r _ (m.2 _ a).1 _ n
  obtain ⟨j,s,v⟩ := p _ a _ t
  refine ⟨j,s,?_⟩
  intro y b q
  rw [e _ a,e _ b]
  exact u _ (m.2 _ b).1 (v _ b q)

theorem localWords.continuous (p : ContinuousBits V f) : localWords V f := by
  intro x a k n
  obtain ⟨_,m,r⟩ := continuous_word p _ n
  exact ⟨_,m,fun _ b q => r _ _ _ _ a b (p.1.2 _ a).2 (p.1.2 _ b).2 q⟩

end IU13B2.Dyadic.InternalTree.Loom
