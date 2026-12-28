import RelayFreshOpen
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

theorem old_get (sys : System V P L T D₀ φ ψ)
    (h : finalOrLess V i) (c : Cut V P i R) (d : Cut V P a Q)
    (l : V.mem a V.omegaTwo) (r : V.sub a i)
    (b : Generic (internalOrder (cut_order sys.iter.orderOn d)) I) {X : E.obj}
    (w : Residual V R a I e X)
    {Z : Set E.obj} (t : Generic (internalOrder (w.orderOn (cut_order sys.iter.orderOn c))) Z) :
    ∃ G, Generic (internalOrder (cut_order sys.iter.orderOn c)) G ∧
      segment V G Q = I ∧ imageFilter e G = Z := by
  obtain ⟨_,it,k⟩ := residual_slice sys.iter d c r
  have _ := h.ord
  exact residual_recover it l k b w t

theorem old_sound [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (h : finalOrLess V i) (c : Cut V P i R) (d : Cut V P a Q)
    (l : V.mem a V.omegaTwo) (r : V.sub a i)
    (b : Generic (internalOrder (cut_order sys.iter.orderOn d)) I) {X : E.obj}
    (w : Residual V R a I e X)
    {Z : Set E.obj} (t : Generic (internalOrder (w.orderOn (cut_order sys.iter.orderOn c))) Z)
    (u : Inclusion E W₀) {F : W₀.obj} (k : Visible u F Z) :
    Actual u X (e.j i) F Z := by
  obtain ⟨G,g,_,rfl⟩ := old_get sys h c d l r b w t
  obtain ⟨J,f₁,rfl⟩ := extend_level sys.iter h c g
  exact actual_old sys f₁ c h.ord g e u k w (fun p m => t.valid _ ⟨p,m,rfl⟩)

end IU13B2.Dyadic.InternalTree.Loom
