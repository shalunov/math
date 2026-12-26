import PosQuot

open MeasureTheory Set
open scoped ENNReal
namespace FD

section Formula
variable {Y : Type} {K : ℕ → Type} [MeasurableSpace Y] [∀ n, MeasurableSpace (K n)]
    (π : ∀ n, Y → K n) (h : ℕ) (ρ : Measure Y)

/-- All finite laws, including probabilities where the mass on the right is one. -/
def HeadFormula : Prop :=
  ∀ ν : Measure Y, IsFiniteMeasure ν →
    ((∀ n, ν.map (π n) ≪ ρ.map (π n)) ↔ ν ≪ ρ) ∧
    ((∀ n, ν.map (π n) ≪ ρ.map (π n)) ↔
      ∃ g : K h → ℝ≥0∞, Measurable g ∧ ν = ρ.withDensity (g ∘ π h) ∧
        (∫⁻ x, g x ∂ρ.map (π h)) = ν univ) ∧
    ((∀ n, ν.map (π n) ≪ ρ.map (π n)) →
      ν = ρ.withDensity ((ν.map (π h)).rnDeriv (ρ.map (π h)) ∘ π h)) ∧
    (∀ g : K h → ℝ≥0∞, Measurable g → ν = ρ.withDensity (g ∘ π h) →
      (ν.map (π h)).rnDeriv (ρ.map (π h)) =ᵐ[ρ.map (π h)] g)

variable {π h ρ}
theorem Detect.formula [IsFiniteMeasure ρ] (D : Detect π h ρ)
    (hm : ∀ n, Measurable (π n)) : HeadFormula π h ρ :=
  fun _ _ => ⟨D.ac hm, D.density hm, D.densityRN hm, fun _ hg => head_unique (hm h) hg⟩
end Formula

variable {X : ℕ → Type} (E : ∀ i, Setoid (X i)) [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) (h : ℕ)

/-- Borel joint prefixes for both choices of σ-algebra on the full quotient. -/
def BothHeadFormula : Prop :=
  @HeadFormula _ _ (qBorel E univ) (fun n => qBorel E (Iio n))
    (proj E) h (qLaw E μ univ) ∧
  @HeadFormula _ _ (qComplete E μ) (fun n => qBorel E (Iio n))
    (proj E) h (qCompleteLaw E μ)

theorem quotient_density [∀ i, IsProbabilityMeasure (μ i)]
    (D : PullCover E μ h (qComplete E μ)) : BothHeadFormula E μ h := by
  have DB : PullCover E μ h (qBorel E univ) := fun S hs => D S (le_qComplete E μ S hs)
  exact ⟨@Detect.formula _ _ (qBorel E univ) (fun n => qBorel E (Iio n)) (proj E) h
           (qLaw E μ univ) inferInstance (borel_detect E μ h DB) (measurable_proj E le_rfl),
         @Detect.formula _ _ (qComplete E μ) (fun n => qBorel E (Iio n)) (proj E) h
           (qCompleteLaw E μ) inferInstance (complete_detect E μ h D)
           (measurable_proj E (le_qComplete E μ))⟩

#print axioms Detect.formula
#print axioms quotient_density
end FD
