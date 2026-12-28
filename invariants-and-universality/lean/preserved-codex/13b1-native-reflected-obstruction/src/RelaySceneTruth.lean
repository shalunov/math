import RelaySceneLogic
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

def sceneDomain (V : ZFCModel.{0}) (u : Option Nat) (s : Nat → V.obj) : V.obj :=
  match u with
  | none => V.omega
  | some i => s i

theorem scene.sat (V : ZFCModel.{0}) (θ : Formula) (r : Nat)
    (u : Option Nat) (ι : Nat → Nat) :
    scene V (fun π s => diagramSat V π (s r) (sceneDomain V u s) (s ∘ ι) θ) := by
  induction θ generalizing r u ι with
  | eq i j => exact scene.same V r (ι i) (ι j)
  | mem i j => exact scene.bit V r (ι i) (ι j)
  | bot => exact scene.bot V
  | imp a b ih jh => exact (ih _ _ _).imp (jh _ _ _)
  | all a ih =>
    simp only [diagramSat]
    have new := ih (r+1) (u.map Nat.succ) (push 0 (fun i => ι i + 1))
    have eq (s : Nat → V.obj) : s ∘ push 0 (fun i => ι i + 1) =
        push (s 0) (fun i => s (ι i + 1)) := by
      funext n
      cases n <;> rfl
    cases u with
    | none =>
      apply scene.allDigits
      apply new.congr
      intro π s
      rw [eq]
      rfl
    | some k =>
      apply scene.allAt k
      apply new.congr
      intro π s
      rw [eq]
      rfl

theorem scene.three (V : ZFCModel.{0}) (θ : Formula) (r i j k : Nat) :
    scene V (fun π s => diagramSat V π (s r) V.omega
      (push (s i) (push (s j) (V.env (s k)))) θ) := by
  apply (scene.sat V θ r none (push i (push j (fun _ => k)))).congr
  intro π s
  have e : s ∘ push i (push j (fun _ => k)) = push (s i) (push (s j) (V.env (s k))) := by
    funext n
    rcases n with _|(_|n) <;> rfl
  rw [e]
  rfl

theorem scene.edge (V : ZFCModel.{0}) (r L i j : Nat) :
    scene V (fun π s => diagramEdge V π (s r) (s L) (s i) (s j)) :=
  scene.three V _ _ _ _ _

theorem scene.pair (V : ZFCModel.{0}) (r i j k : Nat) :
    scene V (fun π s => diagramPair V π (s r) (s i) (s j) (s k)) :=
  scene.three V _ _ _ _ _

theorem scene.dense (V : ZFCModel.{0}) (r P L D : Nat) :
    scene V (fun π s => diagramDense V π (s r) (s P) (s L) (s D)) :=
  scene.three V _ _ _ _ _

end IU13B2.Dyadic.InternalTree.Loom
