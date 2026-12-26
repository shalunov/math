import FD8101Category
import FD8101Measure

/-! InvariantChoice.tex, Theorem 8.10.1. Ordinary classical reading.
The two readings share the coordinate setoids, quotient, prefix maps
and Borel tests. Each reading has its own exceptional coordinates. -/

open Set MeasureTheory
open scoped symmDiff
namespace FD

variable {X : ℕ → Type} [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
  [∀ i, PolishSpace (X i)] [∀ i, BorelSpace (X i)] [∀ i, Nonempty (X i)]
  {E : ∀ i, Setoid (X i)}

/-- Finite detection and representation on every head containing
the exceptions, in category and in completed product measure. -/
theorem printed_finite_detection_8_10_1 (b : CBE E) :
    (((∀ S : Set (Q E univ), IsMeagre (q E ⁻¹' S) → Cover (catSmall X) E S) ↔
        ∃ h, CategoryTail E h) ∧
      ∀ h, CategoryTail E h → ∀ S : Set (Q E univ), BaireMeasurableSet (q E ⁻¹' S) →
        ∃ H : Set (Q E (Iio h)), MeasurableSet[qBorel E (Iio h)] H ∧
          Cover (catSmall X) E (S ∆ (proj E h ⁻¹' H))) ∧
    (∀ (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)],
      ((∀ S : Set (Q E univ), (law μ univ).completion (q E ⁻¹' S) = 0 →
          Cover (msSmall μ) E S) ↔ ∃ h, MeasureTail E μ h) ∧
      ∀ h, MeasureTail E μ h → ∀ S : Set (Q E univ), MeasurableSet[qComplete E μ] S →
        ∃ H : Set (Q E (Iio h)), MeasurableSet[qBorel E (Iio h)] H ∧
          Cover (msSmall μ) E (S ∆ (proj E h ⁻¹' H))) := by
  constructor
  · refine ⟨⟨?_,?_⟩,?_⟩
    · intro all
      by_contra hn
      obtain ⟨S,_,hz,hno⟩ := FiniteDetection.category_witness b hn
      exact hno (all S hz)
    · rintro ⟨h,er⟩ S hs
      exact category_cover b er hs
    · intro h er S hs
      obtain ⟨H,hb,hc,_⟩ := category_detect (S := S) b er hs
      exact ⟨H,hb,hc⟩
  · intro μ prob
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro all
      by_contra hn
      obtain ⟨S,_,hz,hno⟩ := FiniteDetection.measure_witness hn
      exact hno (all S ((Measure.completion_apply _ _).trans hz))
    · rintro ⟨h,er⟩ S hs
      exact measure_cover (S := S) b er ((Measure.completion_apply _ _).symm.trans hs)
    · intro h er S hs
      obtain ⟨H,hb,hc,_⟩ := measure_detect (S := S) b er hs
      exact ⟨H,hb,hc⟩

#print axioms printed_finite_detection_8_10_1
end FD
