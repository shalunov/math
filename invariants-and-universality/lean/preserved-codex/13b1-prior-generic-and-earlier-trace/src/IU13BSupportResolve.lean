import IU13BSupportOriginal

namespace IU13B1.Supports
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


/-- One internal map supplies the positive/negative decision sets for
all subsets, even when none of those subsets is dense. -/
def Resolver (V : ZFCModel.{0}) (P L z : V.obj) :=
  V.Map z (V.power P) (V.power P) ∧
    ∀ x, V.mem x (V.power P) → Reading.Decider V P L x (V.app z x)

theorem resolve (V : ZFCModel.{0}) (P L : V.obj) : ∃ z, Resolver V P L z := by
  obtain ⟨R,r⟩ := V.relate (V.power P) (V.power P) (push P (V.env L))
    (fun s => Reading.Decider V (s 2) (s 3) (s 0) (s 1))
    (by unfold Reading.Decider; int16410)
  change V.Rel _ _ R (Reading.Decider V P L) at r
  apply select r
  intro X _
  obtain ⟨Y,h⟩ := V.cut P (push X (push P (V.env L)))
    (fun s => V.mem (s 0) (s 1) ∨
      ∀ r, V.mem r (s 2) → V.atPair (s 3) r (s 0) → ¬V.mem r (s 1))
    (by int16410)
  exact ⟨Y,(V.laws.power_spec _ _).mpr (fun _ m => ((h _).mp m).1),h⟩

def capTest : Formula :=
  .all (.imp (.mem 0 2)
    (Syntax.iffF (.mem 0 1) (.mem 0 3)))

def noCap : Formula :=
  .all (.imp (.mem 0 3) (.imp capTest .bot))

theorem capped (V : ZFCModel.{0}) (Y p x b d : V.obj) :
    Fragment.Sat V Y (push d (push p (push x (V.env b)))) capTest ↔
      ∀ i, V.mem i Y → V.mem i p → (V.mem i d ↔ V.mem i x) := by
  unfold capTest Syntax.iffF Syntax.both
  simp only [Fragment.Sat,push]
  classical
  grind

end IU13B1.Supports
