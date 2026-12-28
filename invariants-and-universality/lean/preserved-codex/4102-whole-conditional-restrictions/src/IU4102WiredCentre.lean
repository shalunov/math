import IU4102MiddleRealization
import IU4102JointWireCell
import IU4102PrivatePatch
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W I z o k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ : V}
variable {f₂ g₀ g₁ h₀ h₁ D₀ D₁ D₂ Z T x : V}
variable {priv₀ priv₁ local₀ local₁ local₂ local₃ : Prop}

/-- The actual middle reads the same label tape. A shared slot uses
the corresponding wing cell, and every unused slot keeps its old cell. -/
theorem MiddleRealization.wiredCentre
    (pat : DualPattern w a L W k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      priv₀ priv₁ local₀ local₁ local₂ local₃)
    (labels : TripleLabels w c₀ c₁ c₃ c₄ f₂ g₀ g₁ h₀ h₁)
    (mid : MiddleRealization w a k c₂ D₀ D₁ Z i c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ D₂)
    (left : LabelRead w I z o k h₀ D₀ x) (right : LabelRead w I z o k h₁ D₁ x)
    (old : LabelRead w I z o k f₂ Z x) : LabelRead w I z o k f₂ D₂ x := by
  intro n b y nb ny
  by_cases l : Incident c₀ n
  · obtain ⟨s,sn⟩ := l
    obtain ⟨m,sm⟩ := total pat.out₀.common.labels (typed pat.mid₀.common.labels sn).1
    have sh : SharedIndex c₃ c₀ m n := ⟨s,sm,sn⟩
    exact left m b y ((labels.left.common m n sh b).mpr nb) ((mid.left m n sh y).mpr ny)
  by_cases r : Incident c₁ n
  · obtain ⟨s,sn⟩ := r
    obtain ⟨m,sm⟩ := total pat.out₁.common.labels (typed pat.mid₁.common.labels sn).1
    have sh : SharedIndex c₄ c₁ m n := ⟨s,sm,sn⟩
    exact right m b y ((labels.right.common m n sh b).mpr nb) ((mid.right m n sh y).mpr ny)
  exact old n b y nb ((mid.unused n (typed labels.colours.first nb).1 l r y).mpr ny)

/-- Both incident masks depend on the background only through its
first successor row. -/
theorem MiddleRealization.wingBits
    (pat : DualPattern w a L W k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      priv₀ priv₁ local₀ local₁ local₂ local₃)
    (ia : i ∈ a)
    (mid : MiddleRealization w a k c₂ D₀ D₁ Z i c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ D₂)
    (same : SameSplit i Z T) :
    (∀ m n, m ∈ w → Incident c₀ n →
      (LinkBit D₂ i m n ↔ WingBit D₀ T i c₃ c₀ p₂ p₀ q₂ q₀ m n)) ∧
    (∀ m n, m ∈ w → Incident c₁ n →
      (LinkBit D₂ i m n ↔ WingBit D₁ T i c₄ c₁ p₃ p₁ q₃ q₁ m n)) := by
  constructor
  · intro m n mw inc
    refine ((mid.bits ia).left pat mw inc).trans ?_
    simp only [WingBit,same.links]
  intro m n mw inc
  refine ((mid.bits ia).right pat mw inc).trans ?_
  simp only [WingBit,same.links]

#print axioms MiddleRealization.wiredCentre
#print axioms MiddleRealization.wingBits
end IU4102.Native
