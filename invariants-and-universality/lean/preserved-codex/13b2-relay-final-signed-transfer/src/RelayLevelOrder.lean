import RelayTraceRoles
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

structure MovingSide (M : Presentation O) (T D f i : V.obj) : Prop where
  non : ∃ p, O.valid p
  ord : V.Ordinal i
  earlyOn : ∀ p, V.mem p M.carrier → early V p i
  sound : ∀ {G}, ∀ g : Generic O G,
    Actual (checkInclusion M g) M.carrier i (filterObj M g) G
  old : ∀ {G}, ∀ g : Generic O G, ∀ p, V.mem p M.carrier →
    passive (checkInclusion M g) f p (filterObj M g)
  edge : hasEdges V M.carrier M.edges T D f

structure OpenSegment (M : Presentation O) (N : Presentation O') (T D x : V.obj) : Prop where
  cut : Cut V M.carrier x N.carrier
  ord : V.Ordinal x
  keep : ∀ {G}, Generic O G → keepsSlots V G N.carrier x
  part : ∀ {G}, Generic O G → Generic O' (segment V G N.carrier)
  reads : ∀ {G}, ∀ g : Generic O' G, ∃ W, DyadicTables T D x N g W
  observes : ∀ {G}, ∀ g : Generic O G, ∀ b : Generic O' (segment V G N.carrier),
    ∃ W, OpenValues (checkInclusion M g) (filterObj M g) x N b W
  allowed : ∀ p v, V.mem p M.carrier → V.atPair p x v →
    ∃ t, V.mem t N.carrier ∧ Bank13B2.Prefix V p x t ∧ V.atPair T t (V.ordered x v)

variable {O₁ O₂ : IU11121.Forcing.Order V.toSets}
variable {N₁ : Presentation O₁} {N₂ : Presentation O₂}

structure Together (M : Presentation O) (M' : Presentation O')
    (N₁ : Presentation O₁) (N₂ : Presentation O₂) (T D S K f g x z : V.obj) : Prop where
  fromSide : OpenSegment M N₁ T D x
  toSide : OpenSegment M' N₂ S K z
  clock : ∀ a w, V.mem a x → V.atPair f a w → V.mem w z
  inverse : ∀ a w, V.mem a z → V.atPair g a w → V.mem w x
  same : TwoWays N₁ N₂ f g x z

theorem Together.swap (h : Together M M' N₁ N₂ T D S K f g x z) :
    Together M' M N₂ N₁ S K T D g f z x :=
  ⟨h.toSide,h.fromSide,h.inverse,h.clock,h.same.2,h.same.1⟩

theorem Together.slice (h : Together M M' N₁ N₂ T D S K f g x z)
    (o : V.Ordinal i) (d : V.mem x i) (b : Generic O' I) :
    segment V (recoverAt M M' f i b) N₁.carrier =
      recoverAt N₁ N₂ f x (h.toSide.part b) :=
  recover_segment M M' b N₁ N₂ h.fromSide.cut h.toSide.cut (h.toSide.part b)
    h.fromSide.ord h.toSide.ord (o.1 _ d) o h.clock (h.toSide.keep b)

theorem Together.coupled (h : Together M M' N₁ N₂ T D S K f g x z)
    (o : V.Ordinal i) (d : V.mem x i) (b : Generic O' I) :
    coupledSlot (checkInclusion M' b) M.carrier M'.carrier T D x z (recoverAt M M' f i b)
      I (filterObj M' b) := by
  have c := h.toSide.part b
  obtain ⟨w,_,a,r⟩ := RoundTrip.roles (M := N₁) (M' := N₂) (f := f) (g := g) (i := x) (j := z) h.same.1 c (h.slice o d b)
  obtain ⟨W,t⟩ := h.fromSide.reads w
  obtain ⟨U,u⟩ := h.toSide.observes b c
  exact ⟨_,_,h.fromSide.cut,h.toSide.cut,_,_,N₁,N₂,w,c,W,U,t,u,a,r⟩

end IU13B2.Dyadic.InternalTree.Loom
