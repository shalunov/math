import IU921Printed
open InvariantsUniversality.RowPermutation (C Ω μ)
open InvariantsUniversality.TypicalConstantSelection
open Filter MeasureTheory Set

#check InvariantsUniversality.TypicalConstantSelection.WholeComponents.E₃
#print axioms InvariantsUniversality.TypicalConstantSelection.WholeComponents.E₃
#check InvariantsUniversality.TypicalConstantSelection.WholeComponents.sub_F
#print axioms InvariantsUniversality.TypicalConstantSelection.WholeComponents.sub_F
#check InvariantsUniversality.TypicalConstantSelection.WholeComponents.mask_bound
#print axioms InvariantsUniversality.TypicalConstantSelection.WholeComponents.mask_bound
#check InvariantsUniversality.TypicalConstantSelection.WholeComponents.edit
#print axioms InvariantsUniversality.TypicalConstantSelection.WholeComponents.edit
#check InvariantsUniversality.TypicalConstantSelection.WholeComponents.edit_range
#print axioms InvariantsUniversality.TypicalConstantSelection.WholeComponents.edit_range
#check InvariantsUniversality.TypicalConstantSelection.WholeComponents.tagged
#print axioms InvariantsUniversality.TypicalConstantSelection.WholeComponents.tagged
#check InvariantsUniversality.TypicalConstantSelection.WholeComponents.tagged_mem
#print axioms InvariantsUniversality.TypicalConstantSelection.WholeComponents.tagged_mem
#check InvariantsUniversality.TypicalConstantSelection.WholeComponents.tagged_subset
#print axioms InvariantsUniversality.TypicalConstantSelection.WholeComponents.tagged_subset
#check InvariantsUniversality.TypicalConstantSelection.WholeComponents.tagged_reduction
#print axioms InvariantsUniversality.TypicalConstantSelection.WholeComponents.tagged_reduction
#check InvariantsUniversality.TypicalConstantSelection.WholeComponents.classifiable
#print axioms InvariantsUniversality.TypicalConstantSelection.WholeComponents.classifiable
#check InvariantsUniversality.TypicalConstantSelection.WholeComponents.compactMeas
#print axioms InvariantsUniversality.TypicalConstantSelection.WholeComponents.compactMeas
#check InvariantsUniversality.TypicalConstantSelection.WholeComponents.compactBorel
#print axioms InvariantsUniversality.TypicalConstantSelection.WholeComponents.compactBorel
#check InvariantsUniversality.TypicalConstantSelection.WholeComponents.hits
#print axioms InvariantsUniversality.TypicalConstantSelection.WholeComponents.hits
#check InvariantsUniversality.TypicalConstantSelection.WholeComponents.hits_measurable
#print axioms InvariantsUniversality.TypicalConstantSelection.WholeComponents.hits_measurable
#check InvariantsUniversality.TypicalConstantSelection.WholeComponents.hits_subset
#print axioms InvariantsUniversality.TypicalConstantSelection.WholeComponents.hits_subset
#check InvariantsUniversality.TypicalConstantSelection.WholeComponents.hits_injective
#print axioms InvariantsUniversality.TypicalConstantSelection.WholeComponents.hits_injective
#check InvariantsUniversality.TypicalConstantSelection.WholeComponents.decodeCompact
#print axioms InvariantsUniversality.TypicalConstantSelection.WholeComponents.decodeCompact
#check InvariantsUniversality.TypicalConstantSelection.WholeComponents.decode_hits
#print axioms InvariantsUniversality.TypicalConstantSelection.WholeComponents.decode_hits
#check InvariantsUniversality.TypicalConstantSelection.WholeComponents.global_listed
#print axioms InvariantsUniversality.TypicalConstantSelection.WholeComponents.global_listed
#check InvariantsUniversality.TypicalConstantSelection.WholeComponents.labels_of_decomposition
#print axioms InvariantsUniversality.TypicalConstantSelection.WholeComponents.labels_of_decomposition
#check InvariantsUniversality.TypicalConstantSelection.WholeComponents.labels
#print axioms InvariantsUniversality.TypicalConstantSelection.WholeComponents.labels
#check InvariantsUniversality.TypicalConstantSelection.printed_9_2_1
#print axioms InvariantsUniversality.TypicalConstantSelection.printed_9_2_1
#print InvariantsUniversality.TypicalConstantSelection.printed_9_2_1
#print InvariantsUniversality.RowPermutation.rowLaw
#print InvariantsUniversality.RowPermutation.μ
#print F
#print FieldInvariant
#print Projection
#print fieldRead
#print digitRead
#print LightfaceDelta11
#print Hyperarithmetic

example
    (P : Set (Ω × Baire)) (hP : MeasurableSet P)
    (hF : InvariantsUniversality.OrbitCompact.FieldInvariant F P)
    (hK : ∀ x, IsSigmaCompact (Prod.mk x ⁻¹' P))
    (hne : ∀ x, (Prod.mk x ⁻¹' P).Nonempty) :
    (∀ s : Ω → Baire, Measurable s →
      (∀ z : Ω, (z, s z) ∈ P) →
      (∀ᵐ p ∂μ.prod μ, (p.1, s p.2) ∈ P) ∧
      (∀ᶠ p in residual (Ω × Ω), (p.1, s p.2) ∈ P)) ∧
    (∃ y : Baire, (∀ᵐ x ∂μ, (x, y) ∈ P) ∧
       (LightfaceDelta11 P → Hyperarithmetic y)) ∧
    (∃ y : Baire, (∀ᶠ x in residual Ω, (x, y) ∈ P) ∧
       (LightfaceDelta11 P → Hyperarithmetic y)) :=
  printed_9_2_1 P hP hF hK hne
