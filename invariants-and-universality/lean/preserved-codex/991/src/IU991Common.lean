import IU991Mass

/-! Theorem 9.9.1, Source/InvariantChoice.tex 2485–2489. On the
countable support of the restricted law we can discard, simultaneously,
the types null for either original marginal. -/
namespace InvariantsUniversality.StructuralCollision
open Set MeasureTheory HomogeneousHost.Scott

private theorem named_positive {Z : Type*} [MeasurableSpace Z] (ν : Measure Z)
    (F : Z → Diagram) {S : Set IsoType} (hs : S.Countable) :
    ∀ᵐ z ∂ν, ∀ c : S, z ∈ typeCell F c.val → 0 < ν (typeCell F c.val) := by
  let : Countable S := hs.to_subtype
  apply ae_all_iff.mpr
  intro c
  by_cases h : ν (typeCell F c.val) = 0
  · exact (measure_eq_zero_iff_ae_notMem.mp h).mono fun _ hz hc => (hz hc).elim
  · exact Filter.Eventually.of_forall fun _ _ => pos_of_ne_zero h

theorem mass_of_supported {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    (π : Measure (X × Y)) [IsFiniteMeasure π] {A : X → Diagram} {B : Y → Diagram}
    (ha : Measurable A) (hb : Measurable B) {S : Set IsoType} (hs : S.Countable)
    (h : ∀ᵐ p ∂π.restrict (matchSet A B), typeOfDiagram (A p.1) ∈ S) :
    π (matchSet A B) = ∑' c : commonTypes π A B, π (typeRect A B c.val) := by
  have hm : NullMeasurableSet (matchSet A B) π :=
    iso_null π (ha.comp measurable_fst) (hb.comp measurable_snd)
  apply (mass_iff_common π ha hb).mpr
  filter_upwards [(ae_restrict_iff'₀ hm).mp h,
    ae_of_ae_map measurable_fst.aemeasurable (named_positive π.fst A hs),
    ae_of_ae_map measurable_snd.aemeasurable (named_positive π.snd B hs)] with p hp hx hy
  intro he
  let c : S := ⟨typeOfDiagram (A p.1),hp he⟩
  exact ⟨hx c rfl,hy c (same_type.mpr he).symm⟩

#print axioms mass_of_supported
end InvariantsUniversality.StructuralCollision
