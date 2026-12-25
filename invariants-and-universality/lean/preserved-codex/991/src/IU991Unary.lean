import IU991Mass
import IUPrintedIdealChoice9101

/-! Theorem 9.9.1 (3) → (1), Source/InvariantChoice.tex 2460–2461.
Each bit of a real code is the constant truth value of a unary predicate.
Every relation of another arity is empty. -/

namespace InvariantsUniversality.StructuralCollision
open Set MeasureTheory HomogeneousHost.Scott

theorem structural_implies_scalar {X Y : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    (π : Measure (X × Y)) [IsProbabilityMeasure π] (h : StructuralMatches π) :
    ScalarCollisionSafe π := by
  obtain ⟨bits, hm, hi⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated ℝ
  let U (r : ℝ) : Diagram := fun t => if t.length = 1 then bits r else fun _ => false
  have hu : Measurable U := by
    apply measurable_pi_iff.mpr
    intro t
    by_cases ht : t.length = 1
    · simpa only [U, ht, ite_true] using hm
    · simp only [U, ite_eq_right ht]
      exact measurable_const
  have same {r s : ℝ} : typeOfDiagram (U r) = typeOfDiagram (U s) ↔ r = s := by
    constructor
    · intro he
      obtain ⟨e, he⟩ := same_type.mp he
      apply hi
      simpa [U] using he [0]
    · rintro rfl
      rfl
  intro f g hf hg
  have hA := hu.comp hf
  have hB := hu.comp hg
  have cover := (mass_iff_common π hA hB).mp (h _ _ hA hB)
  have safe : ∀ᵐ p ∂π, ¬(f p.1 = g p.2 ∧ f p.1 ∉ realAtoms π.fst f ∩ realAtoms π.snd g) := by
    filter_upwards [cover] with p hp
    rintro ⟨he, hbad⟩
    have hc := hp (same_type.mp (same.mpr he))
    apply hbad
    exact ⟨lt_of_lt_of_le hc.1 (measure_mono fun _ hx => same.mp hx),
      lt_of_lt_of_le hc.2 (measure_mono fun _ hx => same.mp hx)⟩
  simpa only [ae_iff, not_not] using safe

#print axioms structural_implies_scalar

end InvariantsUniversality.StructuralCollision
