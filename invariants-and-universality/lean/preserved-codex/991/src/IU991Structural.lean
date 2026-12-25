import IU991Average
import IU991Common
import IU991Support
import IUPrintedIdealChoice9101

/-! Theorem 9.9.1, (2) → (3). All restrictions and marginals come from π. -/
namespace InvariantsUniversality.StructuralCollision
open Set MeasureTheory HomogeneousHost.Scott ProbabilityTheory
open scoped ProbabilityTheory

variable {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]

/-- Apply the public domination argument to the actual analytic event,
using its measurability in the completion. -/
theorem listed_of_conditional (π : Measure (X × Y)) [IsProbabilityMeasure π]
    (h : ConditionalAtomsSafe π) {A : X → Diagram} {B : Y → Diagram}
    (hm : NullMeasurableSet (matchSet A B) π) : ListedLabels π A B := by
  intro f g hf hg hlist
  obtain ⟨e,he⟩ := exists_surjective_nat Word
  let D := realAtoms π.snd f
  have hc : D.Countable := realAtoms_countable π.snd hf
  have hk : ∀ᵐ x ∂π.fst, ∀ a ∉ D, π.condKernel x (f ⁻¹' {a}) = 0 := by
    filter_upwards [h f hf] with x hx a ha
    exact le_antisymm (le_of_not_gt fun hp => ha (hx a hp)) zero_le
  have hr : ∀ᵐ p ∂(π.fst ⊗ₘ π.condKernel).restrict (matchSet A B),
      ∃ n, f p.2 = g (e n) p.1 := by
    rw [π.disintegrate π.condKernel]
    filter_upwards [ae_restrict_mem₀ hm] with p hp
    obtain ⟨v,hv⟩ := hlist p hp
    obtain ⟨n,rfl⟩ := he v
    exact ⟨n,hv.symm⟩
  have hl := listed_labels_on_restriction π.condKernel f hf
    (fun n => g (e n)) (fun n => hg (e n)) hc.measurableSet hk _ hr
  rw [π.disintegrate π.condKernel] at hl
  exact ⟨D,hc,hl⟩

theorem conditional_implies_structural [StandardBorelSpace X] (π : Measure (X × Y)) [IsProbabilityMeasure π]
    (h : ConditionalAtomsSafe π) : StructuralMatches π := by
  intro A B ha hb
  have hm : NullMeasurableSet (matchSet A B) π :=
    iso_null π (ha.comp measurable_fst) (hb.comp measurable_snd)
  have hl := listed_of_conditional π h hm
  obtain ⟨S,hs,hS⟩ := orbit_supported _ (law_of_listed ha hb hm hl)
  exact mass_of_supported π ha hb hs (ae_left_average _ (ha.comp measurable_fst) hS)

#print axioms listed_of_conditional
#print axioms conditional_implies_structural
end InvariantsUniversality.StructuralCollision
