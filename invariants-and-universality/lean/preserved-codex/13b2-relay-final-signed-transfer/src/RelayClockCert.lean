import RelayClockData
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

def stepCert (V : ZFCModel.{0}) (P L A U f ρ w z a p K : V.obj) :=
  ∃ b j l Q R X Y N τ B N', V.atPair ρ a b ∧ j = V.succ a ∧ l = V.succ b ∧
    Cut V P a Q ∧ Cut V P j R ∧ Cut V P b X ∧ Cut V P l Y ∧
    boundedRows V A X N ∧ rowData V A f X N τ ∧ Rise.Restricted V L X B ∧
    V.Rel A Y N' (oneSignal V A U R L a f τ X Y b B w z) ∧
    necessary V P L p (agrees V Q N K) ∧ necessary V P L p (agrees V R N' K)

theorem dAgree (V : ZFCModel.{0}) [Countable V.obj] (P L p Q N K : Nat) :
    V.D (fun s => necessary V (s P) (s L) (s p) (agrees V (s Q) (s N) (s K))) :=
  dNecessary P L p (event_agree V Q N K)

theorem dStepCert (V : ZFCModel.{0}) [Countable V.obj] (P L A U f ρ w z a p K : Nat) :
    V.D (fun s => stepCert V (s P) (s L) (s A) (s U) (s f) (s ρ) (s w) (s z) (s a) (s p) (s K)) := by
  unfold stepCert Cut early support Rise.Restricted ZFCModel.Rel
  repeat first | apply dOneSignal | apply dRowData | apply dBoundedRows | apply dAgree |
    apply D.succEq | apply D.atPair | apply D.atom | apply D.both |
    apply D.imp | apply D.every | apply D.some | apply D.iff

end IU13B2.Dyadic.InternalTree.Loom
