import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
import Mathlib.MeasureTheory.Measure.Portmanteau

noncomputable section
open Filter Set MeasureTheory
open scoped Topology

namespace ToralAbC.Nested.Descent.Shift.Paired.Native

theorem measurable_cylinder_basis {ι : Type} {A : ι → Type}
    [∀ i, TopologicalSpace (A i)] [∀ i, DiscreteTopology (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, OpensMeasurableSpace (A i)]
    (U : Set (∀ i, A i)) {x : ∀ i, A i} (hU : U ∈ 𝓝 x) :
    ∃ s ∈ measurableCylinders A, s ∈ 𝓝 x ∧ s ⊆ U := by
  rw [nhds_pi, Filter.mem_pi'] at hU
  obtain ⟨I,t,ht,hs⟩ := hU
  let S : Set (∀ i : I, A i) := {f | ∀ i : I, f i ∈ t i}
  have hS : MeasurableSet S := by
    have hS_eq : S = ⋂ i : I, (fun f : (j : I) → A j => f i) ⁻¹' t i := by
      ext f
      simp [S]
    rw [hS_eq]
    exact MeasurableSet.iInter (fun i => (isOpen_discrete (t i)).measurableSet.preimage (measurable_pi_apply i))
  refine ⟨cylinder I S,(mem_measurableCylinders _).mpr ⟨I,S,hS,rfl⟩,?_⟩
  have H : cylinder I S = (I : Set ι).pi t := by
    ext a
    simp only [mem_cylinder,S,mem_ofPred_eq,Finset.restrict,Set.mem_pi]
    exact ⟨fun h i hi => h ⟨i,hi⟩,fun h i => h i i.2⟩
  rw [H]
  exact ⟨set_pi_mem_nhds I.finite_toSet (fun i _ => ht i),hs⟩

theorem probability_tendsto_of_cylinders {ι I : Type} {A : ι → Type}
    [∀ i, TopologicalSpace (A i)] [∀ i, DiscreteTopology (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, OpensMeasurableSpace (A i)]
    [SecondCountableTopology (∀ i, A i)] [OpensMeasurableSpace (∀ i, A i)]
    {l : Filter I} [l.IsCountablyGenerated]
    {P : I → ProbabilityMeasure (∀ i, A i)} {μ : ProbabilityMeasure (∀ i, A i)}
    (h : ∀ s ∈ measurableCylinders A, Tendsto (fun i => (P i : Measure _).real s) l
      (𝓝 ((μ : Measure _).real s))) :
    Tendsto P l (𝓝 μ) := by
  apply isSetRing_measurableCylinders.isSetSemiring.isPiSystem.tendsto_probabilityMeasure_of_tendsto_of_mem
  · intro s hs; exact MeasurableSet.of_mem_measurableCylinders hs
  · intro U hU x hx; exact measurable_cylinder_basis U (hU.mem_nhds hx)
  · intro s hs; exact NNReal.tendsto_coe.mp (h s hs)

#print axioms probability_tendsto_of_cylinders
end ToralAbC.Nested.Descent.Shift.Paired.Native
