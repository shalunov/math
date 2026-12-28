import RelaySceneBoard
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

theorem coScene.deck (V : ZFCModel.{0}) (r D o e J B R p Z k : Nat) :
    coScene V (fun π s => limitedDeck V π (s r) (s D) (s o) (s e) (s J)
      (s B) (s R) (s p) (s Z) (s k)) := by
  unfold limitedDeck
  apply coScene.both
  · exact (scene.satColumn V r D (fun _ => o) housingLaw).co
  iterate 7 apply coScene.allReal
  iterate 7
    apply scene.thenCo
    · apply scene.mem
  exact (scene.bit V (r+7) 0 4).thenCo
    ((scene.deckLine V (r+7) (D+7) (J+7) (B+7) (R+7) 6 5 4 3 2 1).thenCo
      (coScene.beam V (r+7) (D+7) 4 2 0 (o+7) (e+7) (p+7) 6 3 (R+7) (Z+7) (k+7) 1))

theorem coScene.shelf (V : ZFCModel.{0}) (r D i : Nat) (l : List Formula) :
    coScene V (fun π s => limitedShelf V π (s r) (s D) (s i) l) := by
  unfold limitedShelf
  apply coScene.both
  · apply coScene.allList
    exact fun θ _ => (scene.satColumn V r D (fun _ => i) θ).co
  iterate 3 apply coScene.allReal
  iterate 3
    apply scene.thenCo
    · apply scene.mem
  apply scene.thenCo
  · apply (scene.satColumn V (r+3) (D+3) (push 2 (fun _ => 1)) ciExactGraph.choose).congr
    intro π s
    have e : s ∘ push 2 (fun _ => 1) = push (s 2) (V.env (s 1)) := by
      funext j
      cases j <;> rfl
    rw [e]
  apply coScene.allList
  exact fun θ _ => coScene.decision V (r+3) (D+3) 2 1 0 (i+3) (fun _ => i+3) θ

theorem sigmaScene.length (V : ZFCModel.{0}) (r D t T n j : Nat) (p l : Nat) (κ : Fin 24 → Nat) :
    sigmaScene V (fun π s => linkedLength V π ⟨s r,s D,s p,s l,s ∘ κ⟩ (s n) (s t) (s T) (s j)) := by
  unfold linkedLength
  apply sigmaScene.allowed
  · exact fun _ _ _ ⟨_,a,_⟩ => a.1
  apply sigmaScene.allowed
  · exact fun _ _ _ h => h.2.2.1.real
  apply coScene.project
  apply scene.co
  exact (scene.down V (t+2) 1).both ((scene.sub V 1 (T+2)).both
    ((scene.columnLink V (r+2) (D+2) (t+2) 1 0).both
      (scene.linked V (D+2) 1 0 (n+2) (j+2))))

end IU13B2.Dyadic.InternalTree.Loom
