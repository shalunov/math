import RelayStockGeneral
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

def deckVotes (V : ZFCModel.{0}) (U J B R π Z k : V.obj) :=
  Sat V U (V.env V.omega) housingLaw ∧
  ∀ i j A C L H, V.mem i U → V.mem j U → V.mem A U → V.mem C U →
    V.mem L U → V.mem H U → onDeck V J B R i j A C L H →
      universalBeam V U A L π i A C R Z k H

def deckWindow {α : Type} (J B R i a A C L H : α) :=
  push J (push B (push R (push i (push a (push A (push C (push L (fun _ => H))))))))

theorem deckInside (j : V.mem J U) (b : V.mem B U) (r : V.mem R U) (m : V.mem i U)
    (n : V.mem a U) (x : V.mem A U) (y : V.mem C₀ U) (l : V.mem L U) (w : V.mem H U) :
    ∀ u, V.mem (deckWindow J B R i a A C₀ L H u) U :=
  in_push _ (in_push _ (in_push _ (in_push _ (in_push _ (in_push _ (in_push _
    (in_push (V.env H) (fun _ => w) l) y) x) n) m) r) b) j

theorem beamInside (e : V.mem V.empty U) (p : V.mem π U) (m : V.mem i U) (x : V.mem A U)
    (y : V.mem C₀ U) (r : V.mem R U) (z : V.mem Z U) (b : V.mem k U) (w : V.mem H U) :
    ∀ u, V.mem (beamArgs V.empty π i A C₀ R Z k H u) U :=
  fun u => in_push _ (in_push _ (in_push _ (in_push _ (in_push _ (in_push _ (in_push _
    (in_push (V.env H) (fun _ => w) b) z) r) y) x) m) p) e u.val

theorem InnerHull.at_deck (h : InnerHull V l X S U f) (t : ciOnDeck.choose ∈ l)
    (j : V.mem J S) (b : V.mem B S) (r : V.mem R S) (m : V.mem i S) (n : V.mem a S)
    (x : V.mem A S) (y : V.mem C₀ S) (p : V.mem L S) (w : V.mem H S) :
    onDeck V (V.app f J) (V.app f B) (V.app f R) (V.app f i) (V.app f a)
      (V.app f A) (V.app f C₀) (V.app f L) (V.app f H) ↔ onDeck V J B R i a A C₀ L H := by
  have c : finiteSlots (V.env H) := ⟨[H],fun _ => List.mem_cons_self⟩
  have u := deckInside j b r m n x y p w
  have z := ciOnDeck.choose_spec V U h.c.transitive (V.app f ∘ deckWindow J B R i a A C₀ L H)
    (fun i => (h.c.maps.1.2 _ (u i)).1)
  exact (z.symm.trans (h.sat t u)).trans (finiteSlots.full ciOnDeck
    ((((((((c.prepend L).prepend C₀).prepend A).prepend a).prepend i).prepend R).prepend B).prepend J))

end IU13B2.Dyadic.InternalTree.Loom
