import RelayPointSyntax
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

theorem saved_fo (o π z a b c L K i : Nat) :
    Uniform (fun M s => savedGraph M (s o) (s π) (s z) (s a) (s b) (s c) (s L) (s K) (s i)) := by
  unfold savedGraph
  apply con
  · unfold deck ZFCModel.Rel pairRow Bit Address
    packetFO
  apply exF
  apply exF
  apply con
  · apply graph_mapF
  packetFO

def sectionBits (V : ZFCModel.{0}) (o c a b d π z x y : V.obj) :=
  ∃ L K i, savedGraph V o π z a b d L K i ∧ ∃ t, V.mem t c ∧
    (∀ n, V.mem n t ↔ (∃ u, V.mem u x ∧ Address V π a u n) ∨ ∃ u, V.mem u y ∧ Address V π b u n) ∧
    Lit V o L K t i

theorem section_fo (o c a b d π z x y : Nat) :
    Uniform (fun M s => sectionBits M (s o) (s c) (s a) (s b) (s d) (s π) (s z) (s x) (s y)) := by
  unfold sectionBits Address
  repeat first | apply saved_fo | apply lit_uniform | apply SyntaxAll.memF | apply SyntaxAll.pairF | apply SyntaxAll.entryF | apply SyntaxAll.con | apply SyntaxAll.dis | apply SyntaxAll.cond | apply SyntaxAll.exF | apply SyntaxAll.allF

def traceBits (V : ZFCModel.{0}) (o π d r X Y n F : V.obj) :=
  V.mem n F ∧ (∀ i, V.mem i F → V.mem i o ∧ V.mem i X) ∧
  (∃ i, V.mem i F) ∧
  (∀ i, V.mem i F → ∀ j, V.mem j o → V.mem j X → Bit V π Y i j → V.mem j F) ∧
  (∀ i, V.mem i F → ∀ j, V.mem j F → ∃ k, V.mem k F ∧ Bit V π Y k i ∧ Bit V π Y k j) ∧
  ∀ i, V.mem i d → ∃ k, V.mem k F ∧ Bit V π r i k

theorem traceBits_fo (o π d r X Y n F : Nat) : Uniform (fun M s =>
    traceBits M (s o) (s π) (s d) (s r) (s X) (s Y) (s n) (s F)) := by
  unfold traceBits Bit Address
  packetFO

end IU13B2.Dyadic.InternalTree.Loom
