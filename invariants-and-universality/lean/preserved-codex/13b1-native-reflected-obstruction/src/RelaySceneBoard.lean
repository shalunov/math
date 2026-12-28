import RelaySceneDecision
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

theorem scene.satColumn (V : ZFCModel.{0}) (r D : Nat) (ι : Nat → Nat) (θ : Formula) :
    scene V (fun π s => diagramSat V π (s r) (s D) (s ∘ ι) θ) :=
  scene.sat V θ r (some D) ι

theorem scene.satOmega (V : ZFCModel.{0}) (r : Nat) (ι : Nat → Nat) (θ : Formula) :
    scene V (fun π s => diagramSat V π (s r) V.omega (s ∘ ι) θ) :=
  scene.sat V θ r none ι

theorem scene.sub (V : ZFCModel.{0}) (i j : Nat) :
    scene V (fun _ s => V.sub (s i) (s j)) := by
  unfold Sets.sub
  apply scene.allAt
  exact scene.mem V 0 (j+1)

theorem scene.deckLine (V : ZFCModel.{0}) (r D J B R i a A C L H : Nat) :
    scene V (fun π s => diagramSat V π (s r) (s D)
      (deckWindow (s J) (s B) (s R) (s i) (s a) (s A) (s C) (s L) (s H)) ciOnDeck.choose) := by
  apply (scene.satColumn V r D (deckWindow J B R i a A C L H) ciOnDeck.choose).congr
  intro _ s
  have mp (x : Nat) (t : Nat → Nat) : s ∘ push x t = push (s x) (s ∘ t) := by
    funext j
    cases j <;> rfl
  simp only [deckWindow,mp]
  rfl

theorem coScene.beam (V : ZFCModel.{0}) (r D A L q o e p i C R Z k H : Nat) :
    coScene V (fun π s => digitDecision V π (s r) (s D) (s A) (s L) (s q) (s o)
      (beamArgs (s e) (s p) (s i) (s A) (s C) (s R) (s Z) (s k) (s H)) benchStatement) := by
  apply (coScene.decision V r D A L q o (beamArgs e p i A C R Z k H) benchStatement).congr
  intro _ s
  have mp (x : Nat) (t : Nat → Nat) : s ∘ push x t = push (s x) (s ∘ t) := by
    funext j
    cases j <;> rfl
  have eq : s ∘ beamArgs e p i A C R Z k H =
      beamArgs (s e) (s p) (s i) (s A) (s C) (s R) (s Z) (s k) (s H) := by
    funext j
    change (s ∘ deckWindow e p i A C R Z k H) j.val = _
    simp only [deckWindow,mp]
    rfl
  rw [eq]

theorem scene.onColumn (V : ZFCModel.{0}) (r D P L : Nat) (v : Fin 5 → Nat) (κ : Fin 24 → Nat) (θ : Formula) :
    scene V (fun π s => diagramSat V π (s r) (s D)
      (entryLine (s ∘ v) (s P) (s L) (readWindow (s ∘ κ))) θ) := by
  apply (scene.satColumn V r D (entryLine v P L (readWindow κ)) θ).congr
  intro _ s
  rw [entryLine.map,window_map]

theorem scene.onNumbers (V : ZFCModel.{0}) (r P L : Nat) (v : Fin 5 → Nat) (κ : Fin 24 → Nat) (θ : Formula) :
    scene V (fun π s => diagramSat V π (s r) V.omega
      (entryLine (s ∘ v) (s P) (s L) (readWindow (s ∘ κ))) θ) := by
  apply (scene.satOmega V r (entryLine v P L (readWindow κ)) θ).congr
  intro _ s
  rw [entryLine.map,window_map]

end IU13B2.Dyadic.InternalTree.Loom
