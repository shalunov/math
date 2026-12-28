import RelayBindRead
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


def nowAt (V : ZFCModel.{0}) (Ω U B R Z S i A N F : V.obj) (G : Set V.obj) :=
  current V B R U i A N F G ∧ tells V Ω B Z S i N G

def posted (V : ZFCModel.{0}) (Ω P L U B R Z S i A X b N F : V.obj) :=
  V.mem b X ∧ boundedRows V B X N ∧ boundedRows V B X F ∧
    necessary V P L b (nowAt V Ω U B R Z S i A N F)

def movesUntil (V : ZFCModel.{0}) (Ω P L U B R Z S i j : V.obj) :=
  ∀ A X C Y, Cut V B i A → Cut V P i X → Cut V B j C → Cut V P j Y →
    ∀ b N F, posted V Ω P L U B R Z S i A X b N F →
      ∃ q K, Bank13B2.Prefix V q i b ∧ posted V Ω P L U B R Z S j C Y q K F ∧
        necessary V P L q (agrees V A N K)

theorem event_now (V : ZFCModel.{0}) (Ω U B R Z S i A N F : Nat) :
    eventCode V (fun G s => nowAt V (s Ω) (s U) (s B) (s R) (s Z) (s S) (s i) (s A) (s N) (s F) G) :=
  event_and (event_current V B R U i A N F) (event_tells V Ω B Z S i N)

theorem dPosted (V : ZFCModel.{0}) [Countable V.obj] (Ω P L U B R Z S i A X b N F : Nat) :
    V.D (fun s => posted V (s Ω) (s P) (s L) (s U) (s B) (s R) (s Z) (s S) (s i)
      (s A) (s X) (s b) (s N) (s F)) :=
  D.both (D.atom V b X) (D.both (dBoundedRows V B X N) (D.both (dBoundedRows V B X F)
    (dNecessary P L b (event_now V Ω U B R Z S i A N F))))

theorem dMoves (V : ZFCModel.{0}) [Countable V.obj] (Ω P L U B R Z S i j : Nat) :
    V.D (fun s => movesUntil V (s Ω) (s P) (s L) (s U) (s B) (s R) (s Z) (s S) (s i) (s j)) := by
  unfold movesUntil Cut early support Bank13B2.Prefix
  repeat first | apply dPosted | apply D.atPair | apply D.orderedEq | apply D.atom | apply D.both |
                 apply D.imp | apply D.every | apply D.some | apply D.iff
  exact dNecessary (P+9) (L+9) 1 (event_agree V 8 3 0)

end IU13B2.Dyadic.InternalTree.Loom
