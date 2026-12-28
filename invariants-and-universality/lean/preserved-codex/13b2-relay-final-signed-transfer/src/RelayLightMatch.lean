import RelayLightShort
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

variable {Y₂ π₂ T₂ L₂ X₂ P₂ Q₂ : E.obj} {W₂ : Stock E} {H₂ : Set E.obj}

def coverHere (V : ZFCModel.{0}) (H o z D : V.obj) :=
  ∀ X, V.mem X H → realPart V H o X →
    ∀ x, V.mem x H → validHere V H o z X x → V.mem x D

def shines (V : ZFCModel.{0}) (A C R Z i n p : V.obj) (I : Set V.obj) :=
  ∃ q, V.mem q C ∧ V.atPair R p q ∧ ∃ y ∈ I, V.mem y A ∧ Wire V Z i n q y

def beacon (V : ZFCModel.{0}) (U A C R Z i k : V.obj) (I : Set V.obj)
    (E : ZFCModel.{0}) (Y : E.obj) (e : Inclusion V E) (v : V.obj → E.obj) :=
  (∃ N, V.mem N U ∧ Rise.Sheet V i C C C N ∧ coverHere E Y E.omega E.empty (v N)) ∧
  ∀ p y, Fiber V i C I p y → ∀ n, V.mem n V.omega →
    (MarkStem E (e.j k) (v y) (e.j n) ↔ shines V A C R Z i n p I)

theorem beacon.covers
    (m : localJoint E Y₂ W₂ X₂ P₂ Q₂ T₂ L₂) (a : openShelves E Y₂ π₂)
    (v : Visible e G₀ I)
    (y : beacon V U A C₀ R Z i k I E Y₂ e (localRead e G₀))
    (t : E.obj) (u : E.mem t T₂) :
    ∃ p z, Fiber V i C₀ I p z ∧ localRead e G₀ z = t := by
  obtain ⟨N,_,b,c⟩ := y.1
  have h := m.domain a
  have j := c _ m.1.space (real_part m.1) _ (m.1.model.transitive _ h.stock _ u)
    ((local_valid m.1 m.2.1 h).mpr u)
  obtain ⟨z,⟨r,n,l⟩,d⟩ := (visible_members v _ _).mp j
  obtain ⟨p,h₀,_,_,h₁,h₂⟩ := (b _ _).mp l
  exact ⟨p,z,⟨h₀,h₁,r,n,h₂⟩,d⟩

end IU13B2.Dyadic.InternalTree.Loom
