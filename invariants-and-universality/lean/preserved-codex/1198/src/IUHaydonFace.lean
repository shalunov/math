import IUHaydonSplit

/-! The event above the closed splitting set in the zero face, and its
overlap with any event pulled back from the preceding stage. -/

open MeasureTheory Set
open scoped ENNReal

namespace Haydon.Split

variable {X : Type*}

/-- The zero face over F, excluding the graph outside F. -/
def event (F : Set X) (φ : X → Bool) : Set (Space F φ) :=
  proj ⁻¹' F ∩ face F φ false

variable [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) {F : Set X} {φ : X → Bool}

theorem measurable_event (hF : IsClosed F) (φ : X → Bool) :
    MeasurableSet (event F φ) :=
  (measurable_proj hF.measurableSet).inter (measurable_face F φ false)

theorem event_lower (hF : IsClosed F) (hφ : ContinuousOn φ Fᶜ) (hlarge : 3 / 4 ≤ μ F) :
    3 / 8 ≤ law μ F φ (event F φ) := by
  rw [event, law_face_total μ hF hφ]
  calc
    (3 : ℝ≥0∞) / 8 = 3 / 4 / 2 := by
      have he : (4 : ℝ≥0∞) * 2 = 8 := (Nat.cast_mul 4 2).symm
      rw [← he, div_eq_mul_inv, ENNReal.mul_inv (Or.inr ENNReal.ofNat_ne_top)
        (Or.inr two_ne_zero), ← mul_assoc, div_eq_mul_inv, div_eq_mul_inv]
    _ ≤ μ F / 2 := ENNReal.div_le_div_right hlarge 2

theorem event_upper [IsProbabilityMeasure μ] (hF : IsClosed F) (hφ : ContinuousOn φ Fᶜ) :
    law μ F φ (event F φ) ≤ 1 / 2 := by
  rw [event, law_face_total μ hF hφ]
  exact ENNReal.div_le_div_right prob_le_one 2

theorem event_overlap (hF : IsClosed F) (hφ : ContinuousOn φ Fᶜ)
    {s : Set X} (hs : MeasurableSet s) (hsmall : μ s ≤ 1 / 2) :
    law μ F φ (proj ⁻¹' s ∩ event F φ) ≤ 1 / 4 := by
  rw [event, ← inter_assoc, ← preimage_inter, law_face_inter μ hF hφ false hs]
  calc
    μ (s ∩ F) / 2 ≤ 1 / 2 / 2 :=
      ENNReal.div_le_div_right ((measure_mono inter_subset_left).trans hsmall) 2
    _ = 1 / 4 := by
      have he : (2 : ℝ≥0∞) * 2 = 4 := (Nat.cast_mul 2 2).symm
      rw [← he, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
        ENNReal.mul_inv (Or.inr ENNReal.ofNat_ne_top) (Or.inr two_ne_zero)]

end Haydon.Split

#print axioms Haydon.Split.event
#print axioms Haydon.Split.measurable_event
#print axioms Haydon.Split.event_lower
#print axioms Haydon.Split.event_upper
#print axioms Haydon.Split.event_overlap
