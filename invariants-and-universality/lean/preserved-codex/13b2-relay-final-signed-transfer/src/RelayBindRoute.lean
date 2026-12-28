import RelayBindImprove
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


def gate (V : ZFCModel.{0}) (Ω P L U B R Z S δ i b N F : V.obj) :=
  V.mem i δ ∧ ∃ A X, Cut V B i A ∧ Cut V P i X ∧ posted V Ω P L U B R Z S i A X b N F

def gateStep (V : ZFCModel.{0}) (P L B R i b N F j q K H : V.obj) :=
  V.sub i j ∧ Bank13B2.Prefix V q i b ∧
    (∃ A, Cut V B i A ∧ necessary V P L q (agrees V A N K)) ∧
    necessary V P L q (improves V B R F H)

def punctual (V : ZFCModel.{0}) (P L B R δ d j q H : V.obj) :=
  (V.mem d δ → V.sub d j) ∧
  (DenseOn V B R d → necessary V P L q (improves V d R H H))

def travels (V : ZFCModel.{0}) (Ω P L U B R Z S δ : V.obj) :=
  ∀ i j, V.mem i δ → V.mem j δ → V.sub i j → movesUntil V Ω P L U B R Z S i j

theorem dGate [Countable V.obj] (Ω P L U B R Z S δ i b N F : Nat) :
    V.D (fun s => gate V (s Ω) (s P) (s L) (s U) (s B) (s R) (s Z) (s S) (s δ)
      (s i) (s b) (s N) (s F)) := by
  unfold gate Cut early support
  repeat first | apply dPosted | apply D.atPair | apply D.atom | apply D.both | apply D.imp |
                 apply D.some | apply D.every | apply D.iff

theorem dGateStep [Countable V.obj] (P L B R i b N F j q K H : Nat) :
    V.D (fun s => gateStep V (s P) (s L) (s B) (s R) (s i) (s b) (s N) (s F)
      (s j) (s q) (s K) (s H)) := by
  unfold gateStep Cut early support Bank13B2.Prefix
  repeat first | apply D.sub | apply D.atPair | apply D.orderedEq | apply D.atom | apply D.both |
                 apply D.imp | apply D.some | apply D.every | apply D.iff
  · exact dNecessary (P+1) (L+1) (q+1) (event_agree V 0 (N+1) (K+1))
  exact dNecessary P L q (event_improves V B R F H)

theorem dPunctual [Countable V.obj] (P L B R δ d j q H : Nat) :
    V.D (fun s => punctual V (s P) (s L) (s B) (s R) (s δ) (s d) (s j) (s q) (s H)) := by
  unfold punctual DenseOn
  refine ZFCModel.D.both ?_ (ZFCModel.D.imp ?_ (dNecessary P L q (event_improves V d R H H)))
  all_goals int16410

end IU13B2.Dyadic.InternalTree.Loom
