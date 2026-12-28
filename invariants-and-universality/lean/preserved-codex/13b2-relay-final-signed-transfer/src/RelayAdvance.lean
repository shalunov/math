import RelayAgenda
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

def preparedAt (V : ZFCModel.{0}) (P L A a Q X b N F : V.obj) :=
  V.mem b X ∧ boundedRows V A X N ∧ boundedRows V A X F ∧
    necessary V P L b (current V P L A a Q N F)

def advanced (V : ZFCModel.{0}) (P L A Q N a R Y q K F : V.obj) :=
  preparedAt V P L A a R Y q K F ∧ necessary V P L q (agrees V Q N K)

def advance (V : ZFCModel.{0}) (P L A f i a : V.obj) :=
  ∀ u v Q X R Y, V.atPair f i u → V.atPair f a v → Cut V P i Q → Cut V P u X →
    Cut V P a R → Cut V P v Y →
    ∀ b N F, preparedAt V P L A i Q X b N F →
      ∃ q K, Bank13B2.Prefix V q u b ∧ advanced V P L A Q N a R Y q K F

theorem dBoundedRows (V : ZFCModel.{0}) (A X N : Nat) :
    V.D (fun s => boundedRows V (s A) (s X) (s N)) := by
  unfold boundedRows
  int16410

theorem dPreparedAt (V : ZFCModel.{0}) [Countable V.obj] (P L A a Q X b N F : Nat) :
    V.D (fun s => preparedAt V (s P) (s L) (s A) (s a) (s Q) (s X) (s b) (s N) (s F)) :=
  D.both (D.atom V b X) (D.both (dBoundedRows V A X N)
    (D.both (dBoundedRows V A X F) (dNecessary P L b (event_current V P L A a Q N F))))

theorem dAdvanced (V : ZFCModel.{0}) [Countable V.obj] (P L A Q N a R Y q K F : Nat) :
    V.D (fun s => advanced V (s P) (s L) (s A) (s Q) (s N) (s a) (s R) (s Y) (s q) (s K) (s F)) :=
  D.both (dPreparedAt V P L A a R Y q K F)
    (dNecessary P L q (event_agree V Q N K))

theorem dAdvance (V : ZFCModel.{0}) [Countable V.obj] (P L A f i a : Nat) :
    V.D (fun s => advance V (s P) (s L) (s A) (s f) (s i) (s a)) := by
  unfold advance Cut early support Bank13B2.Prefix
  repeat first | apply dPreparedAt | apply dAdvanced | apply D.atPair | apply D.orderedEq | apply D.atom | apply D.both | apply D.imp | apply D.every | apply D.some | apply D.iff

end IU13B2.Dyadic.InternalTree.Loom
