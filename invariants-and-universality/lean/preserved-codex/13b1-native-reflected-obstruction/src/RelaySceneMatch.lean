import RelaySceneDeck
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

theorem sigmaScene.matches (V : ZFCModel.{0}) (l : List Formula) (a b c d : Nat) (ι : Fin 24 → Nat)
    (r D P L : Nat) (κ : Fin 24 → Nat) :
    sigmaScene V (fun π s => limitedMatch V l π (plateAt V s a b c d ι)
      (s r) (s D) (s P) (s L) (s ∘ κ)) := by
  unfold limitedMatch
  apply sigmaScene.allowed
  · exact fun _ _ _ ⟨_,h,_⟩ => h.1
  apply sigmaScene.allowed
  · exact fun _ _ _ h => h.2.2.1.real
  apply coScene.project
  apply coScene.both (scene.down V (r+2) 1).co
  apply coScene.both (scene.sub V 1 (D+2)).co
  apply coScene.both (scene.columnLink V (a+2) (b+2) (r+2) 1 0).co
  apply coScene.allBlock
  intro ρ χ
  apply coScene.allBlock
  intro σ ν
  let t := σ ∘ ρ
  apply scene.co
  apply scene.imp
  · apply scene.allFin
    exact fun i => scene.linked V (t (b+2)) (t 1) (t 0) (σ (χ i)) (ν i)
  apply scene.allList
  intro θ _
  exact (scene.onColumn V (t (r+2)) (t (D+2)) (t (P+2)) (t (L+2)) ν
    (fun i => t (κ i+2)) θ).iff (scene.onNumbers V (t (a+2)) (t (c+2)) (t (d+2))
      (σ ∘ χ) (fun i => t (ι i+2)) θ)

theorem sigmaScene.lastTest (V : ZFCModel.{0}) (a b c d : Nat) (ι : Fin 24 → Nat)
    (n r D i P L : Nat) (κ : Fin 24 → Nat) :
    sigmaScene V (fun π s => ∃ j, linkedLength V π (plateAt V s a b c d ι)
      (s n) (s r) (s D) j ∧ limitedDeck V π (s r) (s D) (s i) (s (κ 0)) j
        (s P) (s L) (s (κ 4)) (s (κ 21)) (s (κ 22))) := by
  apply sigmaScene.allowed
  · exact fun _ _ _ h => h.1.valid
  exact (sigmaScene.length V (a+1) (b+1) (r+1) (D+1) (n+1) 0 (c+1) (d+1)
    (fun j => ι j+1)).both
    (coScene.deck V (r+1) (D+1) (i+1) (κ 0+1) 0 (P+1) (L+1) (κ 4+1) (κ 21+1) (κ 22+1)).project

theorem sigmaScene.tupleAllowed {n : Nat}
    {W : V.obj → (Nat → V.obj) → (Fin n → V.obj) → Prop}
    (b : ∀ π s v, W π s v → ∀ i, V.mem (v i) (C V))
    (h : ∀ (ρ : Nat → Nat) (κ : Fin n → Nat),
      sigmaScene V (fun π s => W π (s ∘ ρ) (s ∘ κ))) :
    sigmaScene V (fun π s => ∃ v, W π s v) := by
  apply (sigmaScene.someBlock (W := W) h).congr
  exact fun _ _ => ⟨fun ⟨x,_,k⟩ => ⟨x,k⟩,fun ⟨x,k⟩ => ⟨x,b _ _ _ k,k⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
