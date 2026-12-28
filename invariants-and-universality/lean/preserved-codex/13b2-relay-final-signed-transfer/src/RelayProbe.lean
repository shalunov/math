import RelayPointCode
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

def readerBoard (V : ZFCModel.{0}) (o a b c : V.obj) (r : GraphReader V) (t u w v : V.obj) :=
  (Computed V o a b r.grid r.nodes r.wires r.labels r.order t o u ∧
    traceBits V o r.index r.dense r.reply r.domain r.edges r.start u ∧ V.mem w c ∧
    ∀ i, V.mem i o → (V.mem i w ↔ ∃ n, V.mem n u ∧ Bit V r.index r.bits i n)) ∧
  V.mem v c ∧ ∀ n, V.mem n o → (V.mem n v ↔ Bit V r.grid t r.zero n)

def digitProbe (V : ZFCModel.{0}) (o a b d c : V.obj) (r : GraphReader V)
    (J F π z x y : V.obj) (β : Prop) :=
  ∃ t u w v, V.mem t c ∧ tapeBits V o J r.observer F r.grid r.listing t ∧
    readerBoard V o a b c r t u w v ∧
    Pass V o c r.tags a a x y v ∧ (sectionBits V o c a b d π z x w ↔ β)

theorem probe_iff (r : GraphReader V) :
    digitProbe V V.omega V.empty V.one V.two (C V) r J F π z x y β ↔
      instantRead V r J F π z x y β := by
  unfold digitProbe instantRead
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl and_assoc)

def readerOf (V : ZFCModel.{0}) (s : Nat → V.obj) (i : Nat) : GraphReader V :=
  ⟨s i,s (i+1),s (i+2),s (i+3),s (i+4),s (i+5),s (i+6),s (i+7),
   s (i+8),s (i+9),s (i+10),s (i+11),s (i+12),s (i+13),s (i+14),s (i+15)⟩

theorem readerBoard_fo (o a b c r t u w v : Nat) : Uniform (fun M s =>
    readerBoard M (s o) (s a) (s b) (s c) (readerOf M s r) (s t) (s u) (s w) (s v)) := by
  unfold readerBoard readerOf Bit Address
  apply con
  · apply con
    · apply reader_compute_fo
    apply con
    · apply traceBits_fo
    packetFO
  packetFO

end IU13B2.Dyadic.InternalTree.Loom
