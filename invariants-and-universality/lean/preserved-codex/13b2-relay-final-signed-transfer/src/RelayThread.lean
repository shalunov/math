import RelayClockTrace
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

def records (V : ZFCModel.{0}) (P L A U f ρ Ω z i j q K : V.obj) :=
  ∀ a, V.mem a j → V.mem a A → ¬ V.mem a i → stepCert V P L A U f ρ Ω z a q K

def traverse (V : ZFCModel.{0}) (P L A U f ρ Ω z i a : V.obj) :=
  ∀ u v Q X R Y, V.atPair ρ i u → V.atPair ρ a v → Cut V P i Q → Cut V P u X →
    Cut V P a R → Cut V P v Y →
    ∀ b N F, preparedAt V P L A i Q X b N F →
      ∃ q K, Bank13B2.Prefix V q u b ∧ advanced V P L A Q N a R Y q K F ∧
        records V P L A U f ρ Ω z i a q K

theorem dRecords (V : ZFCModel.{0}) [Countable V.obj] (P L A U f ρ Ω z i j q K : Nat) :
    V.D (fun s => records V (s P) (s L) (s A) (s U) (s f) (s ρ) (s Ω) (s z) (s i) (s j)
      (s q) (s K)) := by
  unfold records
  apply D.every
  exact D.imp (D.atom V 0 (j+1)) (D.imp (D.atom V 0 (A+1))
    (D.imp (D.neg (D.atom V 0 (i+1))) (dStepCert V (P+1) (L+1) (A+1) (U+1) (f+1) (ρ+1)
      (Ω+1) (z+1) 0 (q+1) (K+1))))

theorem dTraverse (V : ZFCModel.{0}) [Countable V.obj] (P L A U f ρ Ω z i a : Nat) :
    V.D (fun s => traverse V (s P) (s L) (s A) (s U) (s f) (s ρ) (s Ω) (s z) (s i) (s a)) := by
  unfold traverse Cut early support Bank13B2.Prefix
  repeat first | apply dPreparedAt | apply dAdvanced | apply dRecords | apply D.atPair | apply D.orderedEq | apply D.atom | apply D.both | apply D.imp | apply D.every | apply D.some | apply D.iff

def thread (V : ZFCModel.{0}) (P L A U f ρ i j : V.obj) :=
  traverse V P L A U f ρ V.omega V.empty i j

def reaches (V : ZFCModel.{0}) (P L A U f ρ J : V.obj) :=
  ∀ i j, V.mem i J → V.mem i A → V.mem j J → V.mem j A → V.sub i j →
    thread V P L A U f ρ i j

end IU13B2.Dyadic.InternalTree.Loom
