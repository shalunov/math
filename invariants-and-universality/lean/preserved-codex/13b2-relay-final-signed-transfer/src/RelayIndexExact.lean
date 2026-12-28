import RelayIndexVotes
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

theorem Diagram.deck_iff (h : Diagram V π Y d r)
    (s : inColumn V d Y U D) (t : V.isTrans U) (b₀ : downwardClosed V π r D)
    (g : Grid V π) (n : V.mem u D) (w : V.app d u = V.omega)
    (e : V.mem F D) (e₀ : V.app d F = V.empty)
    (j : V.mem J D) (b : V.mem B D) (r₁ : V.mem R D) (p : V.mem P D)
    (z : V.mem Z D) (a : V.mem k D) :
    deckDigits V π r D u F J B R P Z k ↔
    deckVotes V U (V.app d J) (V.app d B) (V.app d R) (V.app d P) (V.app d Z) (V.app d k) := by
  have ω := ((s.2 _).mp n).2
  rw [w] at ω
  refine and_congr (h.zero_labels s n w housingLaw) ⟨?_,?_⟩
  · intro digits i j' A C L H i₀ j₀ x y l v code q q₀
    obtain ⟨i',m,rfl⟩ := h.locate s i₀
    obtain ⟨j'',m',rfl⟩ := h.locate s j₀
    obtain ⟨A',x',rfl⟩ := h.locate s x
    obtain ⟨C',y',rfl⟩ := h.locate s y
    obtain ⟨L',l',rfl⟩ := h.locate s l
    obtain ⟨H',v',rfl⟩ := h.locate s v
    obtain ⟨q',q₁,rfl⟩ := h.locate s (t _ x _ q₀)
    have bit := (h.bit _ _ ((s.2 _).mp q₁).1 ((s.2 _).mp x').1).mpr q₀
    have c := (h.at_deck s t j b r₁ m m' x' y' l' v').mpr code
    have y₁ := digits _ _ _ _ _ _ _ m m' x' y' l' v' q₁ bit c
    have r₂ := y₁.read h g s ω x' l' q₁ n (indicesInBeam e p m x' y' r₁ z a v')
    rwa [w,decodeBeam d e₀] at r₂
  intro votes i j' A C L H q m m' x y l v q₁ bit code
  have c := (h.at_deck s t j b r₁ m m' x y l v).mp code
  have q₀ := (h.bit _ _ ((s.2 _).mp q₁).1 ((s.2 _).mp x).1).mp bit
  apply everyReading.digits h b₀ s
  rw [w,decodeBeam d e₀]
  exact votes _ _ _ _ _ _ ((s.2 _).mp m).2 ((s.2 _).mp m').2 ((s.2 _).mp x).2
    ((s.2 _).mp y).2 ((s.2 _).mp l).2 ((s.2 _).mp v).2 c _ q₀

end IU13B2.Dyadic.InternalTree.Loom
