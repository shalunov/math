import RelayHeightSequence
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

theorem continuous_borel (p : ContinuousBits V f) : BorelMap V f := by
  refine borel_map ⟨p.1,?_⟩
  intro n m
  obtain ⟨k,o,w⟩ := p.2 n m
  obtain ⟨B,h⟩ := V.cut (C V) (push f (V.env n))
    (fun s => ∃ y, V.atPair (s 1) (s 0) y ∧ V.mem (s 2) y) (by int16410)
  have z (x) : V.mem x B ↔ V.mem x (C V) ∧ V.mem n (V.app f x) := by
    refine (h x).trans (and_congr_right fun i => ?_)
    exact ⟨fun ⟨_,t,u⟩ => (map_at p.1 t).symm ▸ u,fun l => ⟨_,(p.1.2 _ i).2,l⟩⟩
  have b : COpen V B := by
    refine ⟨fun _ a => ((z _).mp a).1,?_⟩
    intro x h₀
    obtain ⟨u,r⟩ := (z _).mp h₀
    exact ⟨k,o,fun _ l e => (z _).mpr ⟨l,(w _ _ u l e).mp r⟩⟩
  exact (open_event b).agree fun _ u => (z _).trans (and_iff_right u)

theorem equal_event (p : BorelMap V f) (q : BorelMap V g) :
    Event V (fun x => V.app f x = V.app g x) := by
  obtain ⟨π,j⟩ := grid_exists V
  have h : scene V (fun _ s => ∀ n, V.mem n V.omega → (V.mem n (s 0) ↔ V.mem n (s 1))) := by
    apply scene.allDigits
    exact (scene.mem V 0 1).iff (scene.mem V 0 2)
  have b : ∀ i, BorelMap V (push f (V.env g) i)
    | 0 => p
    | _+1 => q
  apply (h.shows π j _ b).agree
  intro t m
  change (∀ n, V.mem n V.omega → (V.mem n (V.app f t) ↔ V.mem n (V.app g t))) ↔ _
  refine ⟨fun v => V.laws.ext _ _ fun n => ?_,fun e _ _ => by rw [e]⟩
  exact ⟨fun r => (v _ ((V.laws.power_spec _ _).mp (p.1.2 _ m).1 _ r)).mp r,
    fun r => (v _ ((V.laws.power_spec _ _).mp (q.1.2 _ m).1 _ r)).mpr r⟩

def hardPair (V : ZFCModel.{0}) (π A u v : V.obj) (β : Prop) :=
  BorelMap V u ∧ BorelMap V v ∧ ∀ x, V.mem x (C V) →
    (relationWF V V.omega π x ↔ (V.atPair A (V.app u x) (V.app v x) ↔ β))

theorem hardPair.fiber (h : hardPair V π A u v β) (e : vertical V A)
    (k : V.mem y (C V)) :
    Event V (fun x => V.app u x = y ∧ relationWF V V.omega π x) := by
  have r : Event V (fun x => V.atPair A y x) := e _ k
  apply ((pull_event h.1 (event_fixed k)).both
    (eq_event (pull_event h.2.1 r) (constant_event V β))).agree
  intro t m
  exact and_congr_right fun l => by rw [h.2.2 _ m,l]

end IU13B2.Dyadic.InternalTree.Loom
