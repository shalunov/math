import RelayLineConvex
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

theorem clampBits.away (h : clampBits V V.omega a b t x) (k : clampBits V V.omega a b u y)
    (d : ¬bitLess V V.omega b a) (l : bitLess V V.omega x y) :
    ¬bitLess V V.omega x t ∧ ¬bitLess V V.omega u y := by
  constructor
  · rcases h with ⟨e,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
    · exact e.asymm
    · exact ((k.inside d).2 l).elim
    exact bitLess.irrefl
  rcases k with ⟨_,rfl⟩|⟨e,rfl⟩|⟨_,rfl⟩
  · exact ((h.inside d).1 l).elim
  · exact e.asymm
  exact bitLess.irrefl

theorem clampBits.strict (h : clampBits V V.omega a b t x) (k : clampBits V V.omega a b u y)
    (d : ¬bitLess V V.omega b a) (l : bitLess V V.omega x y)
    (p : V.mem t (C V)) (q : V.mem u (C V)) (e : V.mem x (C V)) (w : V.mem y (C V)) :
    bitLess V V.omega t u ∧ insideBits V V.omega t u x ∧ insideBits V V.omega t u y := by
  obtain ⟨b₀,c₀⟩ := h.away k d l
  have y₀ := bit_chain p e b₀ l.asymm
  have x₀ := bit_chain e w l.asymm c₀
  refine ⟨?_,⟨b₀,x₀⟩,y₀,c₀⟩
  rcases bit_compare p e with rfl|t₀|t₀
  · rcases bit_compare w q with rfl|u₀|u₀
    · exact l
    · exact l.trans u₀
    exact (c₀ u₀).elim
  · rcases bit_compare w q with rfl|u₀|u₀
    · exact t₀.trans l
    · exact (t₀.trans l).trans u₀
    exact (c₀ u₀).elim
  exact (b₀ t₀).elim

theorem clampBits.prefix (h : clampBits V V.omega a b t x) (c : clampBits V V.omega a b u y)
    (d : ¬bitLess V V.omega b a) (p : V.mem t (C V)) (q : V.mem u (C V))
    (e : V.mem x (C V)) (w : V.mem y (C V)) (m : V.mem k V.omega) (r : MatchesWord V t u k) :
    MatchesWord V x y k := by
  rcases bit_compare e w with rfl|l|l
  · exact bits_refl _ _ _
  · obtain ⟨_,a₀,b₀⟩ := h.strict c d l p q e w
    exact bits_trans (bits_symm (a₀.prefix p e r m)) (b₀.prefix p w r m)
  obtain ⟨_,a₀,b₀⟩ := c.strict h d l q p w e
  exact bits_trans (bits_symm (b₀.prefix q e (bits_symm r) m)) (a₀.prefix q w (bits_symm r) m)

theorem clampBits.adjacent (h : clampBits V V.omega a b t x) (c : clampBits V V.omega a b u y)
    (d : ¬bitLess V V.omega b a) (p : V.mem t (C V)) (q : V.mem u (C V))
    (e : V.mem x (C V)) (w : V.mem y (C V)) (r : bitNext V V.omega t u) :
    twinBit V V.omega x y := by
  rcases bit_compare e w with l|l|l
  · exact .inl l
  · obtain ⟨_,a₀,b₀⟩ := h.strict c d l p q e w
    rcases r.inside a₀ p q e with rfl|rfl <;> rcases r.inside b₀ p q w with rfl|rfl
    · exact .inl rfl
    · exact .inr (.inl r)
    · exact .inr (.inr r)
    exact .inl rfl
  exact (r.lt.asymm (c.strict h d l q p w e).1).elim

end IU13B2.Dyadic.InternalTree.Loom
