import RelayPickPrevious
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

variable {d : Cross.Stage V P L T D₀ X Y i}

def feasibleAt (V : ZFCModel.{0}) (U A C R Z S i p : V.obj)
    (G I H : Set V.obj) :=
  LocalFilter V C R U I ∧ segment V I A = G ∧ p ∈ I ∧
    ∀ n, V.mem n V.omega → (observedBits V Z I i n ↔ observedBits V S H i n)

theorem feasibleAt.request
    (j : V.mem J V.omegaTwo) (m : V.mem i J) (a : quickRead V P S J)
    (k : Cut V B i A) (l : Cut V B (V.succ i) C₀)
    (g : Generic (internalOrder d.it.orderOn) G) (g' : Generic (internalOrder d.it.orderOn) I)
    (eq : segment V I X = segment V G X)
    (r : nowAt V V.omega U B R Z S i A N F G)
    (nw : boundedRows V B X N) (w : boundedRows V B X F) (u : p ∈ projectedHit V F G) (b : Bank13B2.Prefix V p (V.succ i) q)
    (v : feasibleAt V U A C₀ R Z S i q (projectedHit V N G) (projectedHit V K I) (segment V I Y)) :
    fullRequest V V.omega U B R Z S (V.succ i) A C₀ N K F I := by
  have y := w.on_segment eq
  obtain ⟨⟨_,z,h⟩,e⟩ := r
  obtain ⟨t,o,q',n⟩ := v
  refine ⟨⟨⟨t,?_,?_⟩,tells.join d.it j m a d.left d.right k l g g' eq e o t n⟩,?_⟩
  · unfold agenda at *
    rwa [y]
  · intro p' x s f
    rw [y] at x
    obtain ⟨_,_,_,_,un⟩ := z
    rw [(un _ x).trans (un _ u).symm] at f
    exact prefix_eq b f ▸ q'
  intro x x₀
  have e₀ : projectedHit V N I = projectedHit V N G := by
    exact nw.on_segment eq
  rw [e₀,← o]
  exact ⟨fun v => ⟨v,x₀⟩,fun v => v.1⟩

end IU13B2.Dyadic.InternalTree.Loom
