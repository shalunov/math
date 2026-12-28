import RelaySceneAddress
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

theorem scene.address (V : ZFCModel.{0}) (i j k : Nat) :
    scene V (fun π s => Address V π (s i) (s j) (s k)) := by
  refine ⟨Recordable.address V 0 (i+1) (j+1) (k+1),?_⟩
  intro π d F h
  obtain ⟨_,w⟩ := V.relate V.omega (C V) (push π (push (F i) (push (F j) (V.env (F k)))))
    (fun s => V.atPair (s 3) (s 1) (s 0) ∧ ∃ y z, V.atPair (s 4) (s 1) y ∧ V.atPair (s 5) (s 1) z ∧
      Address V (s 2) (s 0) y z) (by unfold Address; int16410)
  change V.Rel V.omega (C V) _ (fun l x => V.atPair (F i) x l ∧ ∃ y z, V.atPair (F j) x y ∧
    V.atPair (F k) x z ∧ Address V π l y z) at w
  apply (event_some w ?_).agree
  · intro x m
    change _ ↔ Address V π (V.app (F i) x) (V.app (F j) x) (V.app (F k) x)
    constructor
    · rintro ⟨_,_,a,_,_,b,c,f⟩
      rwa [map_at (h i).1 a,map_at (h j).1 b,map_at (h k).1 c]
    intro a
    exact ⟨_,(address_fields d a).1,((h i).1.2 _ m).2,_,_,((h j).1.2 _ m).2,((h k).1.2 _ m).2,a⟩
  intro l v
  apply ((pull_event (h i) (event_fixed (digit_is_real v))).both (address_row d v (h j) (h k))).agree
  intro x m
  constructor
  · exact fun ⟨a,b⟩ => ⟨a ▸ ((h i).1.2 _ m).2,_,_,((h j).1.2 _ m).2,((h k).1.2 _ m).2,b⟩
  rintro ⟨a,_,_,b,c,f⟩
  exact ⟨map_at (h i).1 a,by rwa [map_at (h j).1 b,map_at (h k).1 c]⟩

theorem scene.bit (V : ZFCModel.{0}) (r i j : Nat) :
    scene V (fun π s => Bit V π (s r) (s i) (s j)) := by
  unfold Bit
  apply scene.someAt
  exact scene.address V (i+1) (j+1) 0

theorem scene.same (V : ZFCModel.{0}) (r i j : Nat) :
    scene V (fun π s => sameEntry V π (s r) (s i) (s j)) := by
  unfold sameEntry
  apply scene.allDigits
  exact (scene.bit V (r+1) 0 (i+1)).iff (scene.bit V (r+1) 0 (j+1))

end IU13B2.Dyadic.InternalTree.Loom
