import IU13BWideActual

namespace IU13B1.Causal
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

abbrev Rule := (V : ZFCModel.{0}) → V.obj → V.obj → V.obj → V.obj → Prop

def Express (R : Rule) :=
  ∀ a B i v : Nat, Uniform (fun V s => R V (s a) (s B) (s i) (s v))

def Same (V : ZFCModel.{0}) (X Y i : V.obj) :=
  ∀ j, V.mem j i → ∀ v, V.atPair X j v ↔ V.atPair Y j v

def Prior (V : ZFCModel.{0}) (R : Rule) (a D K : V.obj) :=
  ∀ i, V.mem i D → ∀ v, V.atPair K i v → ∀ X Y, Same V X Y i →
    (R V a X i v ↔ R V a Y i v)

def Solves (V : ZFCModel.{0}) (R : Rule) (a K c B : V.obj) :=
  V.sub B K ∧ ∀ i, V.mem i c → ∀ v, V.atPair K i v →
    (V.atPair B i v ↔ R V a B i v)

theorem solvesF {δ : Rule} (h : Express δ) (a K c B : Nat) :
    Uniform (fun V s => Solves V δ (s a) (s K) (s c) (s B)) := by
  unfold Solves
  packetFO
  apply h

theorem sameF (X Y i : Nat) : Uniform (fun V s => Same V (s X) (s Y) (s i)) := by
  unfold Same
  packetFO

theorem localD {δ : Property} (h : Uniform δ) (V : ZFCModel.{0}) : V.D (δ V) := by
  obtain ⟨_,r⟩ := h
  exact ⟨_,r V⟩

end IU13B1.Causal
