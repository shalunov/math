import RelaySceneBasics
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

theorem scene.generic (V : ZFCModel.{0}) (r U P L B : Nat) :
    scene V (fun π s => diagramGeneric V π (s r) (s U) (s P) (s L) (s B)) := by
  simp only [diagramGeneric_parts,ball_pair]
  repeat first | apply scene.mem | apply scene.bit | apply scene.edge | apply scene.dense | apply scene.allDigits | apply scene.someDigit | apply scene.allAt | apply scene.both | apply scene.imp

theorem scene.value (V : ZFCModel.{0}) (r D B c : Nat) :
    scene V (fun π s => valueTable V π (s r) (s D) (s B) (s c)) := by
  simp only [valueTable_parts,ball_pair,ball_four]
  repeat first | apply scene.real | apply scene.bit | apply scene.same | apply scene.live | apply scene.allAt | apply scene.allDigits | apply scene.someAt | apply scene.someDigit | apply scene.both | apply scene.imp | apply scene.iff

theorem scene.next (V : ZFCModel.{0}) (r D t T P L B c f : Nat) :
    scene V (fun π s => nextDiagram V π (s r) (s D) (s t) (s T) (s P) (s L)
      (s B) (s c) (s f)) := by
  simp only [next_parts]
  repeat first | apply scene.real | apply scene.mem | apply scene.nat | apply scene.congruent | apply scene.down | apply scene.code | apply scene.generic | apply scene.value | apply scene.columnLink | apply scene.drop | apply scene.both

theorem scene.numbering (V : ZFCModel.{0}) (r H : Nat) :
    scene V (fun π s => allNumbers V π (s r) (s H)) := by
  simp only [allNumbers,numberTable,ball_pair]
  repeat first | apply scene.real | apply scene.bit | apply scene.allDigits | apply scene.someAt | apply scene.someDigit | apply scene.both | apply scene.iff

theorem scene.subsetName (V : ZFCModel.{0}) (r H j x : Nat) :
    scene V (fun π s => namesSubset V π (s r) (s H) (s j) (s x)) := by
  unfold namesSubset
  repeat first | apply scene.bit | apply scene.allDigits | apply scene.someAt | apply scene.iff

theorem scene.omegaName (V : ZFCModel.{0}) (r H j : Nat) :
    scene V (fun π s => namesSubset V π (s r) (s H) (s j) V.omega) := by
  unfold namesSubset
  repeat first | apply scene.bit | apply scene.allDigits | apply scene.someDigit | apply scene.iff

theorem scene.gridLine (V : ZFCModel.{0}) (r H t i j k : Nat) :
    scene V (fun π s => Loom.gridLine V π (s r) (s H) (s t) (s i) (s j) (s k)) := by
  simp only [Loom.gridLine,bex_four]
  repeat first | apply scene.bit | apply scene.pair | apply scene.someDigit | apply scene.both

theorem scene.gridMatch (V : ZFCModel.{0}) (r H p : Nat) :
    scene V (fun π s => Loom.gridMatch V π (s r) (s H) (s p)) := by
  simp only [Loom.gridMatch,bex_three,ball_three]
  repeat first | apply scene.bit | apply scene.gridLine | apply scene.address | apply scene.allDigits | apply scene.someDigit | apply scene.both | apply scene.imp

end IU13B2.Dyadic.InternalTree.Loom
