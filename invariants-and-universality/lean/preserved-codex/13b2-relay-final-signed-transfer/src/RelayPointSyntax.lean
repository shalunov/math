import RelayInstantRead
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

theorem tapeBits_fo (o J B F π g t : Nat) :
    Uniform (fun M s => tapeBits M (s o) (s J) (s B) (s F) (s π) (s g) (s t)) := by
  unfold tapeBits ByWitness Bit Address
  packetFO

theorem mark_position_fo (π r d i j n : Nat) :
    Uniform (fun M s => MarkedBit M (s π) (s r) (s d) (s i) (s j) (s n)) := by
  unfold MarkedBit Position Address
  packetFO

theorem reader_compute_fo (o z u π X Y T L t F : Nat) :
    Uniform (fun M s => Computed M (s o) (s z) (s u) (s π) (s X) (s Y) (s T) (s L) (s t) (s o) (s F)) := by
  unfold Computed Downward Computes Success Values Wire Column Bit Address Execute
  repeat first | apply mark_position_fo | apply SyntaxAll.memF | apply SyntaxAll.entryF | apply SyntaxAll.pairF | apply SyntaxAll.subF | apply SyntaxAll.con | apply SyntaxAll.cond | apply SyntaxAll.notF | apply SyntaxAll.toF | apply SyntaxAll.exF | apply SyntaxAll.allF

theorem reader_pass_fo (o c f a x y w : Nat) :
    Uniform (fun M s => Pass M (s o) (s c) (s f) (s a) (s a) (s x) (s y) (s w)) := by
  unfold Pass Fault Active MatchesWord
  repeat first | apply SyntaxAll.tagF | apply SyntaxAll.outF | apply SyntaxAll.memF | apply SyntaxAll.entryF | apply SyntaxAll.con | apply SyntaxAll.dis | apply SyntaxAll.cond | apply SyntaxAll.notF | apply SyntaxAll.toF | apply SyntaxAll.exF | apply SyntaxAll.allF

end IU13B2.Dyadic.InternalTree.Loom
