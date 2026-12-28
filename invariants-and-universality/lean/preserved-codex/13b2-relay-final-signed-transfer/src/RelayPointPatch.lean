import RelayShorterWorld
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

theorem patch_event {p : V.obj → Prop} (m : V.mem t (C V)) (h : Event V p) (b : Prop) :
    Event V (fun x => (x = t → b) ∧ (x ≠ t → p x)) :=
  ((event_fixed m).imp (constant_event V b)).both ((event_fixed m).neg.imp h)

theorem patch_map (o : BorelMap V f) (m : V.mem t (C V)) (n : V.mem y (C V)) :
    ∃ g, BorelMap V g ∧ V.app g t = y ∧ ∀ x, V.mem x (C V) → x ≠ t → V.app g x = V.app f x := by
  obtain ⟨r,z⟩ := V.relate (C V) (C V) (push t (push y (V.env f)))
    (fun s => (s 0 = s 2 → s 1 = s 3) ∧ (s 0 ≠ s 2 → V.atPair (s 4) (s 0) (s 1))) (by int16410)
  change V.Rel (C V) (C V) r (fun a b => (a = t → b = y) ∧ (a ≠ t → V.atPair f a b)) at z
  obtain ⟨g,l,k⟩ := select z (by
    intro x h
    by_cases e : x = t
    · exact ⟨y,n,fun _ => rfl,fun q => False.elim (q e)⟩
    exact ⟨_,(o.1.2 x h).1,fun q => False.elim (e q),fun _ => (o.1.2 x h).2⟩)
  have e := (k _ m).1 rfl
  have u (x) (a : V.mem x (C V)) (b : x ≠ t) : V.app g x = V.app f x :=
    (map_at o.1 ((k _ a).2 b)).symm
  refine ⟨g,⟨l,?_⟩,e,u⟩
  intro A v
  refine (patch_event m (o.2 A v) (V.mem y A)).agree ?_
  intro x i
  by_cases j : x = t
  · simp only [j,e,ne_eq,not_true_eq_false,forall_const, false_implies,and_true]
  simp [j,u x i j]

end IU13B2.Dyadic.InternalTree.Loom
