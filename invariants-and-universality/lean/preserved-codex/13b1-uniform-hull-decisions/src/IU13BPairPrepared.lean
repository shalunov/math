import IU13BPairPairedLimit

namespace IU13B1.PairedCuts
open IU13B1.Hulls
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000
open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}
open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}
variable {R₁ S₁ D₁ K₁ T₁ A₁ U₁ H₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ : V.obj}
variable {l₁ : List Formula}
open IU13B1.Hulls IU13B1.Overlap
variable {u₀ b₀ q₀ J₀ d₀ q₁ t₀ c₀ t₁ a₀ p₀ τ₀ σ₀ ξ θ : V.obj}

open IU13B1.Supports
variable {i c m w : V.obj}

variable {o : V.obj}
variable {β : V.obj}

open IU13B1.Causal
variable {W' : ZFCModel.{0}} {T' X' Y' A' H' F' I' B' E'₀ : V.obj}
variable {V' : ZFCModel.{0}} {B'₀ : Stock V}

open IU13B1.Prior

open IU13B1.Gap


variable {h g₁ y₁ : V.obj}
def InteriorLimit (V : ZFCModel.{0}) (i : V.obj) :=
  (∃ k, V.mem k i) ∧ ∀ k, V.mem k i → ∃ l, V.mem l i ∧ V.mem k l

def Prepared (V : ZFCModel.{0}) (P L A j q : V.obj) :=
  ∀ i, (V.mem i j ∨ i = j) → V.mem i A → InteriorLimit V i →
    ∀ Q, Cut V P i Q → ∀ y, Bank13B2.Prefix V q i y → Timely V Q L A y i

def Advance (V : ZFCModel.{0}) (P L A i j : V.obj) :=
  ∀ Q R, Cut V P i Q → Cut V P j R →
    ∀ b F, Reading.Master V Q L A b → Front V P Q L A i b F → Prepared V P L A i b →
      ∃ q, Reading.Master V R L A q ∧ Bank13B2.Prefix V q i b ∧ Tracks V R L j q F ∧
        Prepared V P L A j q

def Advances (V : ZFCModel.{0}) (P L A t : V.obj) :=
  ∀ i j, V.mem i t → V.mem i A → V.mem j t → V.mem j A → V.sub i j → Advance V P L A i j

theorem dTimely (V : ZFCModel.{0}) (P L A q t : Nat) :
    V.D (fun s => Timely V (s P) (s L) (s A) (s q) (s t)) := by
  unfold Timely Prompt DecidedAt early support DenseOn
  int16410

theorem dPrepared (V : ZFCModel.{0}) (P L A j q : Nat) :
    V.D (fun s => Prepared V (s P) (s L) (s A) (s j) (s q)) := by
  unfold Prepared InteriorLimit Cut early support Bank13B2.Prefix
  repeat first | apply dTimely | apply ZFCModel.D.atom | apply ZFCModel.D.equal | apply ZFCModel.D.atPair | apply ZFCModel.D.orderedEq | apply ZFCModel.D.both | apply ZFCModel.D.either | apply ZFCModel.D.iff | apply ZFCModel.D.imp | apply ZFCModel.D.some | apply ZFCModel.D.every

end IU13B1.PairedCuts
