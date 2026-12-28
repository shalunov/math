import RelaySingleInput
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

def rereadBy (d : Cross.Stage V P L T D₀ X Y i)
    (g : Generic (internalOrder d.it.orderOn) G) (U C R f τ : V.obj)
    (I : Set V.obj) (H : Set (d.world g).obj) :=
  let e := checkInclusion d.site (d.before g)
  raisedFilter V U C R i I (d.world g) (localValue e ((d.before g).name τ) f) H

theorem newRows.realize [Countable V.obj]
    (y : newRows d U B R f C₀ τ K)
    (j : V.mem J V.omegaTwo) (m : V.mem i J) (a : quickRead V P S J)
    (k : Cut V B i A) (l : Cut V B (V.succ i) C₀)
    (g : Generic (internalOrder d.it.orderOn) G)
    (v : Visible (checkInclusion d.site (d.before g)) ((d.before g).name τ)
      (ownFilter V U f (projectedHit V N G)))
    (r : nowAt V V.omega U B R Z S i A N F G)
    (nw : boundedRows V B X N) (w : boundedRows V B X F)
    (u : p ∈ projectedHit V F G) (b : Bank13B2.Prefix V p (V.succ i) q)
    (x : t ∈ segment V G X) {W : Stock (d.world g)}
    (z : DyadicTables T D₀ i d.site (d.before g) W)
    {H : Set (d.world g).obj} (o : Generic (tripleOrder W) H)
    (s : feasibleAt V U A C₀ R Z S i q (projectedHit V N G)
      (rereadBy d g U C₀ R f τ (projectedHit V N G) H) (alongClosure d g H)) :
    ∃ I, ∃ e : OrderOn V P L, Generic (internalOrder e) I ∧
      t ∈ I ∧ (∃ p ∈ I, ∃ u, V.atPair p i u) ∧
      fullRequest V V.omega U B R Z S (V.succ i) A C₀ N K F I := by
  obtain ⟨I,g',eq,b',t'⟩ := y.along g v z o
  obtain ⟨w₀,i₀⟩ := o.nonempty
  obtain ⟨p',y',u₁,v₁,_⟩ := (along_slots z o w₀).mp i₀
  have t₀ : t ∈ segment V I X := eq.symm ▸ x
  have p₀ : p' ∈ segment V I Y := b'.symm ▸ y'
  refine ⟨I,d.it.orderOn,g',t₀.1,⟨p',p₀.1,u₁,v₁⟩,?_⟩
  apply feasibleAt.request (d := d) j m a k l g g' eq r nw w u b
  rw [b',t']
  exact s

end IU13B2.Dyadic.InternalTree.Loom
