import RelayPressSat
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

theorem Recordable.diagramEdge (V : ZFCModel.{0}) (π r L i j : Nat) :
    Recordable V (fun s => diagramEdge V (s π) (s r) (s L) (s i) (s j)) := by
  exact record_three V (IU11121.Forcing.Syntax.entry 0 1 2) π r L i j

theorem Recordable.diagramDense (V : ZFCModel.{0}) (π r P L D : Nat) :
    Recordable V (fun s => diagramDense V (s π) (s r) (s P) (s L) (s D)) := by
  exact record_three V ownDense π r P L D

theorem Recordable.diagramPair (V : ZFCModel.{0}) (π r i j k : Nat) :
    Recordable V (fun s => diagramPair V (s π) (s r) (s i) (s j) (s k)) := by
  exact record_three V (IU11121.Forcing.Syntax.ordered 0 1 2) π r i j k

theorem Recordable.liveBit (V : ZFCModel.{0}) (π r B i j : Nat) :
    Recordable V (fun s => liveBit V (s π) (s r) (s B) (s i) (s j)) := by
  unfold Loom.liveBit
  repeat first | apply Recordable.nat | apply Recordable.bit | apply Recordable.diagramEdge | apply Recordable.both | apply Recordable.some

theorem Recordable.codeOrder (V : ZFCModel.{0}) (π r P L : Nat) :
    Recordable V (fun s => codeOrder V (s π) (s r) (s P) (s L)) := by
  simp only [codeOrder_parts]
  repeat first | apply Recordable.nat | apply Recordable.bit | apply Recordable.diagramEdge | apply Recordable.every | apply Recordable.imp | apply Recordable.both

theorem Recordable.diagramGeneric (V : ZFCModel.{0}) (π r U P L B : Nat) :
    Recordable V (fun s => diagramGeneric V (s π) (s r) (s U) (s P) (s L) (s B)) := by
  simp only [diagramGeneric_parts]
  repeat first | apply Recordable.nat | apply Recordable.atom | apply Recordable.bit | apply Recordable.diagramEdge | apply Recordable.diagramDense | apply Recordable.every | apply Recordable.some | apply Recordable.imp | apply Recordable.both

end IU13B2.Dyadic.InternalTree.Loom
