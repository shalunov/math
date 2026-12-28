import RelayRefineAgenda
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

def station (V : ZFCModel.{0}) (P L A J f i b N F : V.obj) :=
  V.mem i J ∧ V.mem i A ∧ ∃ u Q X, V.atPair f i u ∧ Cut V P i Q ∧ Cut V P u X ∧
    preparedAt V P L A i Q X b N F

def carriesTo (V : ZFCModel.{0}) (P L f i b N F q K B : V.obj) :=
  ∃ u Q, V.atPair f i u ∧ Cut V P i Q ∧ Bank13B2.Prefix V q u b ∧
    necessary V P L q (agrees V Q N K) ∧ necessary V P L q (improves V P L F B)

def onTime (V : ZFCModel.{0}) (P L J D j q B : V.obj) :=
  (V.mem D J → V.sub D j) ∧
  (DenseOn V P L D → necessary V P L q (improves V D L B B))

def through (V : ZFCModel.{0}) (P L f i b N F j q K B : V.obj) :=
  V.sub i j ∧ carriesTo V P L f i b N F q K B

def spanBelow (V : ZFCModel.{0}) (P L A J f : V.obj) :=
  ∀ i j, V.mem i J → V.mem i A → V.mem j J → V.mem j A → V.sub i j → advance V P L A f i j

theorem event_improves (V : ZFCModel.{0}) (B L F K : Nat) :
    eventCode V (fun G s => improves V (s B) (s L) (s F) (s K) G) := by
  unfold improves
  repeat first | apply event_signal | apply event_entry | apply event_mem | apply event_and | apply event_all | apply event_imp

theorem dStation (V : ZFCModel.{0}) [Countable V.obj] (P L A J f i b N F : Nat) :
    V.D (fun s => station V (s P) (s L) (s A) (s J) (s f) (s i) (s b) (s N) (s F)) := by
  unfold station Cut early support
  repeat first | apply dPreparedAt | apply D.atPair | apply D.atom | apply D.both | apply D.imp | apply D.some | apply D.every | apply D.iff

theorem dThrough (V : ZFCModel.{0}) [Countable V.obj] (P L f i b N F j q K B : Nat) :
    V.D (fun s => through V (s P) (s L) (s f) (s i) (s b) (s N) (s F) (s j) (s q) (s K) (s B)) := by
  unfold through carriesTo Cut early support Bank13B2.Prefix
  repeat first | apply D.sub | apply D.atPair | apply D.orderedEq | apply D.atom | apply D.both | apply D.imp | apply D.some | apply D.every | apply D.iff
  · exact dNecessary (P+2) (L+2) (q+2) (event_agree V 0 (N+2) (K+2))
  exact dNecessary (P+2) (L+2) (q+2) (event_improves V (P+2) (L+2) (F+2) (B+2))

theorem dOnTime (V : ZFCModel.{0}) [Countable V.obj] (P L J D j q B : Nat) :
    V.D (fun s => onTime V (s P) (s L) (s J) (s D) (s j) (s q) (s B)) := by
  unfold onTime DenseOn
  refine ZFCModel.D.both ?_ (ZFCModel.D.imp ?_ (dNecessary P L q (event_improves V D L B B)))
  all_goals int16410

end IU13B2.Dyadic.InternalTree.Loom
