import RelaySceneRows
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

variable {P Q : act V}

theorem scene.congr (h : scene V P)
    (u : ∀ π s, P π s ↔ Q π s) : scene V Q :=
  ⟨h.writes.congr (fun _ => u _ _),fun π g F f =>
    (h.shows π g F f).agree (fun _ _ => u _ _)⟩

theorem scene.neg (h : scene V P) : scene V (fun π s => ¬ P π s) :=
  ⟨h.writes.neg,fun π g F f => (h.shows π g F f).neg⟩

theorem scene.both (h : scene V P) (k : scene V Q) :
    scene V (fun π s => P π s ∧ Q π s) :=
  ⟨h.writes.both k.writes,fun π g F f => (h.shows π g F f).both (k.shows π g F f)⟩

theorem scene.imp (h : scene V P) (k : scene V Q) :
    scene V (fun π s => P π s → Q π s) :=
  ⟨h.writes.imp k.writes,fun π g F f => (h.shows π g F f).imp (k.shows π g F f)⟩

theorem scene.either (h : scene V P) (k : scene V Q) :
    scene V (fun π s => P π s ∨ Q π s) := by
  apply (h.neg.imp k).congr
  intro π s
  tauto

theorem scene.iff (h : scene V P) (k : scene V Q) :
    scene V (fun π s => P π s ↔ Q π s) := by
  apply ((h.imp k).both (k.imp h)).congr
  intro π s
  tauto

theorem scene.bot (V : ZFCModel.{0}) : scene V (fun _ _ => False) :=
  ⟨Recordable.bot V,fun _ _ _ _ => constant_event V _⟩

theorem scene.someDigit {W : V.obj → (Nat → V.obj) → V.obj → Prop}
    (h : scene V (fun π s => W π (fun j => s (j+1)) (s 0))) :
    scene V (fun π s => ∃ i, V.mem i V.omega ∧ W π s i) := by
  constructor
  · apply Recordable.some
    exact (Recordable.nat V 0).both
      (h.writes.withIndex (push 1 (push 0 (fun i => i+2))))
  intro π g F f
  obtain ⟨_,m⟩ := h.rows π f
  apply event_some m
  intro i k
  obtain ⟨b,a,u⟩ := atReal_constant V (digit_is_real k)
  have l := h.shows π g (push b F) (by
    intro j
    cases j with
    | zero => exact a
    | succ j => exact f j)
  exact l.agree (fun t m => by
    change W π (valuesAt V F t) (V.app b t) ↔ W π (valuesAt V F t) i
    rw [u _ m])

theorem scene.allDigits {W : V.obj → (Nat → V.obj) → V.obj → Prop}
    (h : scene V (fun π s => W π (fun j => s (j+1)) (s 0))) :
    scene V (fun π s => ∀ i, V.mem i V.omega → W π s i) := by
  apply (scene.someDigit (W := fun π s i => ¬ W π s i) h.neg).neg.congr
  intro π s
  simp only [not_exists,not_and,not_not]

end IU13B2.Dyadic.InternalTree.Loom
