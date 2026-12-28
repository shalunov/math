import RelayRangeBoard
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

def limitedDeck (V : ZFCModel.{0}) (π r D o e J B R p Z k : V.obj) :=
  diagramSat V π r D (V.env o) housingLaw ∧
    ∀ i, V.mem i (C V) → ∀ j, V.mem j (C V) → ∀ A, V.mem A (C V) →
    ∀ Y, V.mem Y (C V) → ∀ L, V.mem L (C V) → ∀ H, V.mem H (C V) →
    ∀ q, V.mem q (C V) → V.mem i D → V.mem j D → V.mem A D → V.mem Y D →
      V.mem L D → V.mem H D → V.mem q D → Bit V π r q A →
      diagramSat V π r D (deckWindow J B R i j A Y L H) ciOnDeck.choose →
      digitDecision V π r D A L q o (beamArgs e p i A Y R Z k H) benchStatement

theorem limitedDeck_iff (m : V.mem D (C V)) (π r o e J B R p Z k : V.obj) :
    limitedDeck V π r D o e J B R p Z k ↔ deckDigits V π r D o e J B R p Z k := by
  refine and_congr Iff.rfl ⟨?_,?_⟩
  · intro h i j A Y L H q a b c d u v w
    exact h _ (below_real m a) _ (below_real m b) _ (below_real m c) _ (below_real m d)
      _ (below_real m u) _ (below_real m v) _ (below_real m w) a b c d u v w
  intro h i _ j _ A _ Y _ L _ H _ q _
  exact h i j A Y L H q

theorem liftable.deck (r D o e J B R p Z k : Nat) :
    liftable (fun V _ π s => limitedDeck V π (s r) (s D) (s o) (s e) (s J)
      (s B) (s R) (s p) (s Z) (s k)) := by
  unfold limitedDeck
  apply liftable.both
  · exact liftable.column r D (fun _ => o) housingLaw
  iterate 7 apply liftable.allReal
  iterate 7
    apply liftable.imp
    · apply liftable.mem
  exact (liftable.bit (r+7) 0 4).imp
    ((liftable.deckLine (r+7) (D+7) (J+7) (B+7) (R+7) 6 5 4 3 2 1).imp
      (liftable.beam (r+7) (D+7) 4 2 0 (o+7) (e+7) (p+7) 6 3 (R+7) (Z+7) (k+7) 1))

end IU13B2.Dyadic.InternalTree.Loom
