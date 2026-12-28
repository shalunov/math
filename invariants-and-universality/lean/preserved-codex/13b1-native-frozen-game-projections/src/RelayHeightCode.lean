import RelayIntervalWorld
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

def relationWF (V : ZFCModel.{0}) (o π x : V.obj) :=
  ∀ S, V.sub S o → (∃ i, V.mem i S) →
    ∃ i, V.mem i S ∧ ∀ j, V.mem j S → ¬Bit V π x i j

def reachesHeight (V : ZFCModel.{0}) (o π x i a : V.obj) :=
  ∃ F, ∀ u, V.mem u a → ∃ j, V.mem j o ∧ V.atPair F u j ∧ Bit V π x i j ∧
    ∀ v k, V.mem v u → V.atPair F v k → Bit V π x j k

def highAt (V : ZFCModel.{0}) (o O π A i : V.obj) :=
  ∀ a, V.mem a O → ∃ b x, V.mem b O ∧ V.mem a b ∧ V.mem x A ∧ reachesHeight V o π x i b

theorem dHeight (V : ZFCModel.{0}) (o π x i a : Nat) :
    V.D (fun s => reachesHeight V (s o) (s π) (s x) (s i) (s a)) := by
  unfold reachesHeight Bit Address
  int16410

theorem dHigh (V : ZFCModel.{0}) (o O π A i : Nat) :
    V.D (fun s => highAt V (s o) (s O) (s π) (s A) (s i)) := by
  unfold highAt reachesHeight Bit Address
  int16410

theorem reachesHeight.lower (h : reachesHeight V V.omega π x i b)
    (p : V.mem b V.omegaOne) (q : V.mem a b) :
    ∃ j, V.mem j V.omega ∧ Bit V π x i j ∧ reachesHeight V V.omega π x j a := by
  obtain ⟨F,t⟩ := h
  obtain ⟨j,k,_,e,w⟩ := t _ q
  refine ⟨j,k,e,F,?_⟩
  intro u l
  have sub : V.sub a b := (V.laws.omegaOne_spec.1.1.2.1 _ p) _ q
  obtain ⟨_,m,n,_,r⟩ := t _ (sub _ l)
  exact ⟨_,m,n,w _ _ l n,r⟩

theorem highAt.enlarge (h : highAt V V.omega V.omegaOne π A i) (p : V.sub A B) :
    highAt V V.omega V.omegaOne π B i := by
  intro a u
  obtain ⟨_,_,b,n,m,t⟩ := h _ u
  exact ⟨_,_,b,n,p _ m,t⟩

end IU13B2.Dyadic.InternalTree.Loom
