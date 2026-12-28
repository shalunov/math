import RelayPressRules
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

open IU13B1.Reflection

theorem Recordable.valueTable (V : ZFCModel.{0}) (π r D B c : Nat) :
    Recordable V (fun s => valueTable V (s π) (s r) (s D) (s B) (s c)) := by
  simp only [valueTable_parts]
  repeat first | apply Recordable.real | apply Recordable.nat | apply Recordable.atom | apply Recordable.bit | apply Recordable.liveBit | apply Recordable.sameEntry | apply Recordable.every | apply Recordable.some | apply Recordable.imp | apply Recordable.iff | apply Recordable.both

theorem Recordable.forcingDiagram (V : ZFCModel.{0}) (π r D P L B c : Nat) :
    Recordable V (fun s => forcingDiagram V (s π) (s r) (s D) (s P) (s L) (s B) (s c)) := by
  simp only [forcingDiagram_parts]
  repeat first | apply Recordable.real | apply Recordable.nat | apply Recordable.atom | apply Recordable.congruentRows | apply Recordable.wellFoundedDiagram | apply Recordable.downwardClosed | apply Recordable.codeOrder | apply Recordable.diagramGeneric | apply Recordable.valueTable | apply Recordable.both

theorem Recordable.numberTable (V : ZFCModel.{0}) (π r H : Nat) :
    Recordable V (fun s => numberTable V (s π) (s r) (s H)) := by
  unfold Loom.numberTable
  repeat first | apply Recordable.real | apply Recordable.nat | apply Recordable.atom | apply Recordable.bit | apply Recordable.every | apply Recordable.some | apply Recordable.imp | apply Recordable.iff | apply Recordable.both

theorem Recordable.allNumbers (V : ZFCModel.{0}) (π r H : Nat) :
    Recordable V (fun s => allNumbers V (s π) (s r) (s H)) := by
  unfold Loom.allNumbers
  repeat first | apply Recordable.numberTable | apply Recordable.nat | apply Recordable.bit | apply Recordable.every | apply Recordable.some | apply Recordable.imp | apply Recordable.both

theorem Recordable.namesSubset (V : ZFCModel.{0}) (π r H i x : Nat) :
    Recordable V (fun s => namesSubset V (s π) (s r) (s H) (s i) (s x)) := by
  unfold Loom.namesSubset
  repeat first | apply Recordable.nat | apply Recordable.atom | apply Recordable.bit | apply Recordable.every | apply Recordable.some | apply Recordable.imp | apply Recordable.iff | apply Recordable.both

theorem Recordable.gridLine (V : ZFCModel.{0}) (π r H t i j k : Nat) :
    Recordable V (fun s => gridLine V (s π) (s r) (s H) (s t) (s i) (s j) (s k)) := by
  unfold Loom.gridLine
  repeat first | apply Recordable.nat | apply Recordable.bit | apply Recordable.diagramPair | apply Recordable.some | apply Recordable.both

theorem Recordable.gridMatch (V : ZFCModel.{0}) (π r H p : Nat) :
    Recordable V (fun s => gridMatch V (s π) (s r) (s H) (s p)) := by
  unfold Loom.gridMatch
  repeat first | apply Recordable.nat | apply Recordable.bit | apply Recordable.address | apply Recordable.gridLine | apply Recordable.some | apply Recordable.every | apply Recordable.imp | apply Recordable.both

end IU13B2.Dyadic.InternalTree.Loom
