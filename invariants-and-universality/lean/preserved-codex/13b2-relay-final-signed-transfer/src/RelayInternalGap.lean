import RelayInternalRefusal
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

theorem SampleExtension.gap (θ : SilverLanguage.Formula (Fin 2))
    (h : SampleExtension M (sharpRequests V θ l) (silverReversed θ :: forms) X A U f B Y G)
    (i : V.mem τ A) (j : p ∈ G) (bad : ∀ w, ¬ canOffer V (silverReversed θ) M.edges τ p w) :
    hasNewGap V θ U Y (V.app f M.carrier) (V.app f M.edges) B (V.app f p) (V.app f τ) := by
  have a := (h.elect.localF.inside _ j).1
  have e : SetOf V B = ownFilter V A f G := by
    ext z
    refine (h.visible z).trans ?_
    exact ⟨fun ⟨_,j,e⟩ => (show _ = z from e) ▸ j,fun k => ⟨z,k,rfl⟩⟩
  have d := h.missing θ (by simp) i j bad
  refine ⟨?_,(h.hull.c.reflects a h.elect.hasP).mpr (h.elect.localF.inside _ j).2,?_,
    (h.hull.refusal_at (by simp [sharpRequests]) h.elect.hasL i a).mpr bad,
    ⟨h.parameter i,d⟩,?_⟩
  · exact (h.visible _).mpr ⟨_,(own_iff h.hull.c a).mpr j,rfl⟩
  · rw [e]
    exact h.generic
  intro t
  obtain ⟨z,k⟩ := (section_every _ _ _).mp t ⟨_,h.parameter i⟩
  exact d z k

structure MarkedGap (M : Presentation O) (θ : SilverLanguage.Formula (Fin 2))
    (l forms : List Formula) (X A U f B Y : V.obj) (G : Set V.obj)
    (τ p α β₀ D s : V.obj) : Prop where
  sample : SampleExtension M (sharpRequests V θ l) (silverReversed θ :: forms) X A U f B Y G
  name : V.mem τ A
  valid : O.valid p
  start : p ∈ G
  old : signedGround M θ τ p α β₀ D s
  copied : SmallBundle V U θ (V.app f M.carrier) (V.app f M.edges) (V.app f τ) (V.app f p)
    (V.app f α) (V.app f β₀) (V.app f D) (V.app f s)
  original : sectionHolds V U (silverEvery θ)
  gap : hasNewGap V θ U Y (V.app f M.carrier) (V.app f M.edges) B (V.app f p) (V.app f τ)
  allExtensions : ∀ {I}, ∀ g : Generic O I, p ∈ I →
    ∀ a, ¬ silverAt (extension M g) θ (g.name τ) a

end IU13B2.Dyadic.InternalTree.Loom
