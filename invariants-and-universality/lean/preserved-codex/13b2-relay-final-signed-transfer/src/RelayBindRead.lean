import RelaySeamBits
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

def tells (V : ZFCModel.{0}) (Ω B Z S i N : V.obj) (G : Set V.obj) :=
  ∀ a, V.mem a i → ∀ j, j = V.succ a → ∀ X, Cut V B j X →
    ∀ n, V.mem n Ω →
      (observedBits V Z (segment V (projectedHit V N G) X) a n ↔ observedBits V S G a n)

theorem event_early_cut (V : ZFCModel.{0}) (B j X : Nat) :
    eventCode V (fun _ s => Cut V (s B) (s j) (s X)) := by
  apply event_static
  intro ι
  change V.D (fun s => Cut V (s (ι B)) (s (ι j)) (s (ι X)))
  unfold Cut early support
  int16410

theorem event_succ (V : ZFCModel.{0}) (j a : Nat) :
    eventCode V (fun _ s => s j = V.succ (s a)) :=
  event_static V _ (fun ι => ZFCModel.D.succEq V (ι j) (ι a))

theorem event_wire (V : ZFCModel.{0}) (Z a n p q : Nat) :
    eventCode V (fun _ s => Wire V (s Z) (s a) (s n) (s p) (s q)) := by
  apply event_static
  intro ι
  change V.D (fun s => Wire V (s (ι Z)) (s (ι a)) (s (ι n)) (s (ι p)) (s (ι q)))
  unfold Wire
  int16410

theorem event_tells (V : ZFCModel.{0}) (Ω B Z S i N : Nat) :
    eventCode V (fun G s => tells V (s Ω) (s B) (s Z) (s S) (s i) (s N) G) := by
  unfold tells observedBits Cross.segment
  change eventCode V (fun G s => ∀ a, V.mem a (s i) → ∀ j, j = V.succ a →
    ∀ X, Cut V (s B) j X → ∀ n, V.mem n (s Ω) →
      ((∃ p, (p ∈ projectedHit V (s N) G ∧ V.mem p X) ∧ ∃ q,
        (q ∈ projectedHit V (s N) G ∧ V.mem q X) ∧ Wire V (s Z) a n p q) ↔
      ∃ p ∈ G, ∃ q ∈ G, Wire V (s S) a n p q))
  repeat first | apply event_signal | apply event_succ | apply event_early_cut | apply event_wire |
                 apply event_mem | apply event_read | apply event_iff | apply event_and |
                 apply event_all | apply event_imp | apply event_ex

end IU13B2.Dyadic.InternalTree.Loom
