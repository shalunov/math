import RelayLevelResult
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

variable {O₁ O₂ : IU11121.Forcing.Order V.toSets}
variable {N₁ : Presentation O₁} {N₂ : Presentation O₂}
variable {B' F' : E.obj}

def nameCopies (N₁ : Presentation O₁) (N₂ : Presentation O₂) (T f x v w : V.obj) :=
  ∀ {I}, ∀ b : Generic O₂ I, ∀ {G}, ∀ _y : Generic O₁ G, G = recoverAt N₁ N₂ f x b →
    reveals V G I → reveals V I G → permitted V T x G v →
      ∃ A, Visible (checkInclusion N₂ b) A G ∧
        interpret (extension N₂ b) A ((checkInclusion N₂ b).j v) = b.name w

theorem Together.copy_name (h : Together M M' N₁ N₂ T D S K f g x z)
    (y : Generic O₁ (segment V G N₁.carrier)) (b : Generic O₂ (segment V I N₂.carrier))
    (r : segment V G N₁.carrier = recoverAt N₁ N₂ f x b)
    (m : ∀ p ∈ G, V.mem p M.carrier) (n : ∀ q ∈ I, V.mem q M'.carrier)
    (u : Visible e F' G) (t : Visible e B' I)
    (a : V.mem p M.carrier) (l : V.atPair p x v) (d : Prior V M.carrier G p x)
    (k : nameCopies N₁ N₂ T f x v w) : twinValues E F' B' (e.j x) (e.j z) (e.j v) (e.j w) := by
  obtain ⟨p',p₀,c,j⟩ := h.fromSide.allowed _ _ a l
  have v₀ := d p' ((h.fromSide.cut _).mp p₀).1 c
  obtain ⟨_,_,e₁,e₂⟩ := RoundTrip.roles (M := N₁) (M' := N₂) (f := f) (g := g) (i := x) (j := z)
    h.same.1 b r
  exact twin_visible e u t h.fromSide.cut h.toSide.cut m n N₂ b
    (k b y r e₁ e₂ ⟨p',⟨v₀,p₀⟩,j⟩)

def linkedName (M : Presentation O) (M' : Presentation O') (T D S K f g x z v w : V.obj) :=
  ∃ O₁ O₂ : IU11121.Forcing.Order V.toSets, ∃ N₁ : Presentation O₁, ∃ N₂ : Presentation O₂,
    Together M M' N₁ N₂ T D S K f g x z ∧ nameCopies N₁ N₂ T f x v w

theorem twin_at_slots (o : V.Ordinal i) (s : V.Ordinal j) (m : V.mem p M.carrier)
    (b₀ : early V p i) (q₀ : early V q j)
    (k : ∀ x v z w, V.atPair p x v → V.atPair f x z → V.atPair q z w →
      linkedName M M' T D S K f g x z v w) : twinPair M M' f g i j p q := by
  constructor
  · intro I b F u x v z w l t d n
    obtain ⟨_,_,N₁,N₂,h,r⟩ := k _ _ _ _ l t d
    have eq := h.slice o (b₀ _ ⟨_,l⟩) b
    have b' := h.toSide.part b
    obtain ⟨y,_⟩ := RoundTrip.roles (M := N₁) (M' := N₂) (f := f) (g := g) (i := x) (j := z)
      h.same.1 b' eq
    exact h.copy_name y b' eq (fun _ h₀ => u.inside h₀) (to_meets M' b).inside
      u.seen (filter_mem M' b) m l n r
  intro G y B u x v z w l t d n
  obtain ⟨_,_,N₁,N₂,h,r⟩ := k _ _ _ _ l t d
  have eq := h.swap.slice s (q₀ _ ⟨_,d⟩) y
  have y' := h.fromSide.part y
  obtain ⟨b,b',_⟩ := RoundTrip.roles (M := N₂) (M' := N₁) (f := g) (g := f) (i := z) (j := x)
    h.same.2 y' eq
  exact h.copy_name y' b b' (to_meets M y).inside (fun _ h₀ => u.inside h₀)
    (filter_mem M y) u.seen m l n r

end IU13B2.Dyadic.InternalTree.Loom
