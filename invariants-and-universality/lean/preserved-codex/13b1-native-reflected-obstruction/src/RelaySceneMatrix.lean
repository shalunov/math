import RelaySceneMatch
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

theorem sigmaScene.test (V : ZFCModel.{0}) (a b c d : Nat) (ι : Fin 24 → Nat) (n z x y : Nat)
    (θ : Formula) (l checks : List Formula) (β : Prop) :
    sigmaScene V (fun π s => limitedDigits V θ l checks (plateAt V s a b c d ι)
      (s n) π (s z) (s x) (s y) β) := by
  unfold limitedDigits
  apply sigmaScene.allowed
  · rintro _ _ _ ⟨_,_,_,_,_,_,_,_,_,t,_⟩
    exact t.diagram.real
  apply sigmaScene.allowed
  · rintro _ _ _ ⟨_,_,_,_,_,_,_,_,t,_⟩
    exact t.diagram.column.1
  apply sigmaScene.allowed
  · rintro _ _ _ ⟨_,_,_,_,_,_,_,t,_⟩
    exact below_real t.diagram.column.1 t.diagram.carrier
  apply sigmaScene.allowed
  · rintro _ _ _ ⟨_,_,_,_,_,_,t,_⟩
    exact below_real t.diagram.column.1 t.diagram.order
  apply sigmaScene.allowed
  · rintro _ _ _ ⟨_,_,_,_,_,t,_⟩
    exact digit_is_real t.diagram.filter
  apply sigmaScene.allowed
  · rintro _ _ _ ⟨_,_,_,_,t,_⟩
    exact t.diagram.values.code
  apply sigmaScene.allowed
  · rintro _ _ _ ⟨_,_,_,t,_⟩
    exact t.chart.1.1
  apply sigmaScene.allowed
  · rintro _ _ _ ⟨_,_,t,_⟩
    exact below_real t.diagram.column.1 t.omega
  apply sigmaScene.allowed
  · rintro _ _ _ ⟨_,t,h⟩
    exact below_real t.diagram.column.1 h.2.1
  apply sigmaScene.tupleAllowed
  · exact fun _ _ _ h i => below_real h.1.diagram.column.1 (h.1.enters i)
  intro ρ κ
  let f := fun i => ρ (i+9)
  apply sigmaScene.both (coScene.probe V (decidingLaws l) β (f z) (f x) (f y)
    (ρ 8) (ρ 7) (ρ 6) (ρ 5) (ρ 4) (ρ 3) (ρ 2) (ρ 1) κ).project
  apply sigmaScene.both (scene.gridMatch V (ρ 8) (ρ 2) (κ 4)).co.project
  apply sigmaScene.both (scene.mem V (ρ 0) (ρ 7)).co.project
  apply sigmaScene.both (scene.bit V (ρ 8) (ρ 0) (ρ 4)).co.project
  apply sigmaScene.both (coScene.decision V (ρ 8) (ρ 7) (ρ 6) (ρ 5) (ρ 0) (ρ 1) κ θ).project
  apply sigmaScene.both (sigmaScene.matches V checks (f a) (f b) (f c) (f d) (f ∘ ι)
    (ρ 8) (ρ 7) (ρ 6) (ρ 5) κ)
  exact (coScene.shelf V (ρ 8) (ρ 7) (ρ 1) shelfLaws).project.both
    (sigmaScene.lastTest V (f a) (f b) (f c) (f d) (f ∘ ι)
      (f n) (ρ 8) (ρ 7) (ρ 1) (ρ 6) (ρ 5) κ)

end IU13B2.Dyadic.InternalTree.Loom
