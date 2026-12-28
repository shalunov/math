import RelaySceneMember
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

variable {W : V.obj → (Nat → V.obj) → V.obj → Prop}

theorem scene.allAt (i : Nat)
    (h : scene V (fun π s => W π (fun j => s (j+1)) (s 0))) :
    scene V (fun π s => ∀ x, V.mem x (s i) → W π s x) := by
  constructor
  · apply Recordable.every
    exact (Recordable.atom V 0 (i+2)).imp
      (h.writes.withIndex (push 1 (push 0 (fun j => j+2))))
  intro π g F m
  have a := scene.allDigits (W := fun π s x => V.mem x (s i) → W π s x)
    ((scene.mem V 0 (i+1)).imp h)
  apply (a.shows π g F m).agree
  intro t u
  have k := (V.laws.power_spec _ _).mp (((m i).1.2 _ u).1)
  exact ⟨fun b x n => b x (k _ n) n,fun b x _ => b x⟩

theorem scene.someAt (i : Nat)
    (h : scene V (fun π s => W π (fun j => s (j+1)) (s 0))) :
    scene V (fun π s => ∃ x, V.mem x (s i) ∧ W π s x) := by
  apply (scene.allAt (W := fun π s x => ¬ W π s x) i h.neg).neg.congr
  intro π s
  exact ⟨fun m => Classical.byContradiction fun k => m fun x b a => k ⟨x,b,a⟩,
    fun ⟨x,b,a⟩ m => m x b a⟩

theorem scene.ne (V : ZFCModel.{0}) (i : Nat) :
    scene V (fun _ s => s i ≠ V.empty) := by
  apply (scene.someAt (V := V) (W := fun _ _ _ => ¬ False) i (scene.bot V).neg).congr
  intro _ s
  constructor
  · rintro ⟨x,u,_⟩ e
    exact V.laws.empty_spec _ (e ▸ u)
  intro h
  by_contra k
  exact h (V.laws.ext _ _ (fun x => iff_of_false (fun m => k ⟨x,m,not_false⟩) (V.laws.empty_spec _)))

end IU13B2.Dyadic.InternalTree.Loom
