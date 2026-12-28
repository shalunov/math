import RelayStockLift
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

def deckDigits (V : ZFCModel.{0}) (π r D o e J B R p Z k : V.obj) :=
  diagramSat V π r D (V.env o) housingLaw ∧
    ∀ i j A C L H q, V.mem i D → V.mem j D → V.mem A D → V.mem C D →
      V.mem L D → V.mem H D → V.mem q D → Bit V π r q A →
      diagramSat V π r D (deckWindow J B R i j A C L H) ciOnDeck.choose →
      digitDecision V π r D A L q o (beamArgs e p i A C R Z k H) benchStatement

theorem Diagram.at_deck (h : Diagram V π Y d r) (s : inColumn V d Y U D) (t : V.isTrans U)
    (j : V.mem J D) (b : V.mem B D) (w : V.mem R D)
    (m : V.mem i D) (n : V.mem a D) (x : V.mem A D) (y : V.mem C₀ D)
    (l : V.mem L D) (z : V.mem H D) :
    diagramSat V π r D (deckWindow J B R i a A C₀ L H) ciOnDeck.choose ↔
      onDeck V (V.app d J) (V.app d B) (V.app d R) (V.app d i) (V.app d a)
        (V.app d A) (V.app d C₀) (V.app d L) (V.app d H) := by
  have u := deckInside j b w m n x y l z
  exact (h.sat s _ _ (fun i => ((s.2 _).mp (u i)).1)).trans
    (ciOnDeck.choose_spec V U t _ (fun i => ((s.2 _).mp (u i)).2))

theorem indicesInBeam (e : V.mem F D) (p : V.mem P D) (m : V.mem i D) (x : V.mem A D)
    (y : V.mem C₀ D) (r : V.mem R D) (z : V.mem Z D) (b : V.mem k D) (w : V.mem H D) :
    ∀ u, V.mem (beamArgs F P i A C₀ R Z k H u) D :=
  fun u => in_push _ (in_push _ (in_push _ (in_push _ (in_push _ (in_push _ (in_push _
    (in_push (V.env H) (fun _ => w) b) z) r) y) x) m) p) e u.val

theorem decodeBeam (d : V.obj) (e : V.app d F = V.empty)
    (P i A C₀ R Z k H : V.obj) :
    V.app d ∘ beamArgs F P i A C₀ R Z k H =
      beamArgs V.empty (V.app d P) (V.app d i) (V.app d A) (V.app d C₀)
        (V.app d R) (V.app d Z) (V.app d k) (V.app d H) := by
  funext t
  let s := push F (push P (push i (push A (push C₀ (push R (push Z (push k (V.env H))))))))
  change (V.app d ∘ s) t.val = _
  unfold s
  have mp (x : V.obj) (r : Nat → V.obj) :
      V.app d ∘ push x r = push (V.app d x) (V.app d ∘ r) := by
    funext i
    cases i <;> rfl
  simp only [mp,e]
  rfl

end IU13B2.Dyadic.InternalTree.Loom
