import RelaySceneBlocks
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

theorem coScene.wf (V : ZFCModel.{0}) (r : Nat) :
    coScene V (fun π s => wellFoundedDiagram V π (s r)) := by
  unfold wellFoundedDiagram
  apply coScene.allReal
  apply scene.co
  repeat first | apply scene.ne | apply scene.bit | apply scene.neg | apply scene.imp |
    apply scene.someAt | apply scene.allAt

theorem coScene.diagram (V : ZFCModel.{0}) (r D P L B c : Nat) :
    coScene V (fun π s => forcingDiagram V π (s r) (s D) (s P) (s L) (s B) (s c)) := by
  simp only [forcingDiagram_parts]
  apply coScene.both
  · exact (scene.real V r).co.both ((scene.congruent V r).co.both (coScene.wf V r))
  apply scene.co
  repeat first | apply scene.down | apply scene.mem | apply scene.nat | apply scene.code |
    apply scene.generic | apply scene.value | apply scene.both

theorem scene.window (V : ZFCModel.{0}) (r D P L : Nat) (κ : Fin 24 → Nat) (θ : Formula) :
    scene V (fun π s => diagramSat V π (s r) (s D)
      (requestSlots V (s P) (s L) (readWindow (s ∘ κ))) θ) := by
  apply (scene.sat V θ r (some D) (push P (push L (readWindow κ)))).congr
  intro π s
  rw [slot_rule]
  rfl

theorem scene.reply (V : ZFCModel.{0}) (r P L : Nat) (κ : Fin 24 → Nat) (θ : Formula) :
    scene V (fun π s => diagramSat V π (s r) V.omega
      (push (s P) (push (s L) (readWindow (s ∘ κ)))) θ) := by
  apply (scene.sat V θ r none (push P (push L (readWindow κ)))).congr
  intro π s
  rw [slot_rule]
  rfl

theorem coScene.probe (V : ZFCModel.{0}) (l : List Formula) (β : Prop)
    (z x y r D P L B c H i : Nat) (κ : Fin 24 → Nat) :
    coScene V (fun π s => realProbe V l π (s z) (s x) (s y) β
      (s r) (s D) (s P) (s L) (s B) (s c) (s H) (s i) (s ∘ κ)) := by
  have m := scene.allFin (W := fun _ s j => V.mem (s (κ j)) (s D))
    (fun j => scene.mem V (κ j) D)
  have a := scene.allList (l := l) (W := fun π s θ => diagramSat V π (s r) (s D)
      (requestSlots V (s P) (s L) (readWindow (s ∘ κ))) θ) (fun θ _ => scene.window V _ _ _ _ _ θ)
  have v := (scene.numbering V r H).both ((scene.mem V i D).both
    ((scene.omegaName V r H i).both (m.both ((scene.subsetName V r H (κ 5) z).both
    ((scene.subsetName V r H (κ 6) x).both ((scene.subsetName V r H (κ 7) y).both
      (a.both (scene.reply V r B i κ (probe_formula β).choose))))))))
  apply ((coScene.diagram V r D P L B c).both v.co).congr
  intro π s
  constructor
  · rintro ⟨a₀,b₀,c₀,d₀,e₀,f₀,g₀,h₀,i₀,j₀⟩
    exact ⟨a₀,b₀,c₀,d₀,e₀,f₀,g₀,h₀,i₀,j₀⟩
  intro k
  exact ⟨k.diagram,k.chart,k.omega,k.natural,k.enters,k.zed,k.input,k.output,k.axioms,k.accepts⟩

end IU13B2.Dyadic.InternalTree.Loom
