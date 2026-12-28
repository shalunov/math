import RelaySeparateSouslin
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

def sinkTest (V : ZFCModel.{0}) (π x S : V.obj) :=
  (∃ i, V.mem i S) → ∃ i, V.mem i S ∧ ∀ j, V.mem j S → ¬Bit V π x i j

theorem sinkTest.iff (V : ZFCModel.{0}) (π x : V.obj) :
    relationWF V V.omega π x ↔ ∀ S, V.mem S (C V) → sinkTest V π x S :=
  ⟨fun h S s => h S ((V.laws.power_spec _ _).mp s),
   fun h S s => h S ((V.laws.power_spec _ _).mpr s)⟩

theorem scene.sinks (V : ZFCModel.{0}) :
    scene V (fun π s => sinkTest V π (s 0) (s 1)) := by
  have nonempty : scene V (fun _ s => ∃ i, V.mem i (s 1)) := by
    apply (scene.ne V 1).congr
    intro π s
    constructor
    · intro p
      by_contra! q
      exact p (V.laws.ext _ _ fun n => iff_of_false (q n) (V.laws.empty_spec n))
    rintro ⟨_,m⟩ e
    exact V.laws.empty_spec _ (e ▸ m)
  unfold sinkTest
  apply nonempty.imp
  apply scene.someAt
  apply scene.allAt
  exact (scene.bit V 2 1 0).neg

theorem sink_event (d : Grid V π) (p : BorelMap V f) (q : BorelMap V g) :
    Event V (fun t => sinkTest V π (V.app f t) (V.app g t)) := by
  have a : ∀ i, BorelMap V (push f (V.env g) i)
    | 0 => p
    | _+1 => q
  exact (scene.sinks V).shows _ d _ a

theorem splitChart.onto (d : Grid V π) (k : splitChart V π f g)
    (a : V.mem x (C V)) (b : V.mem y (C V)) :
    ∃ t, V.mem t (C V) ∧ V.app f t = x ∧ V.app g t = y := by
  obtain ⟨t,m,p⟩ := join_bits d x y
  exact ⟨_,m,k.2.2 _ _ _ a b m p⟩

end IU13B2.Dyadic.InternalTree.Loom
