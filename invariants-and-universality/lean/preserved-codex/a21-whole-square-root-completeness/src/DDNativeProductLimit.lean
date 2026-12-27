import DDNativeDensity
import DDNativeErgodic
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Topology.Homeomorph.Lemmas

namespace ToralAbC.Nested.Descent.Shift.Paired.Native
open Function Filter Set MeasureTheory TopologicalSpace
open scoped Topology symmDiff

theorem paired_cylinder_clopen {ι A : Type} [MeasurableSpace A] [TopologicalSpace A]
    [DiscreteTopology A] {s : Set ((ι → A) × (ι → A))}
    (hs : s ∈ pairedCylinders ι A) : IsClopen s := by
  obtain ⟨t,ht,rfl⟩ := hs
  obtain ⟨I,S,_,rfl⟩ := (mem_measurableCylinders t).mp ht
  have hb : IsClopen S := isClopen_discrete _
  have hC : IsClopen (cylinder (α:=fun _ : ι ⊕ ι => A) I S) := by
    unfold cylinder
    exact
      hb.preimage (Finset.continuous_restrict I)
  exact hC.preimage (Homeomorph.sumPiEquivProdPi ι ι (fun _ : ι ⊕ ι => A)).symm.continuous_toFun

theorem probabilityReal_limit_clopen {X I : Type} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] [HasOuterApproxClosed X] {L : Filter I}
    {P : I → ProbabilityMeasure X} {μ : ProbabilityMeasure X} (hP : Tendsto P L (𝓝 μ))
    {s : Set X} (hs : IsClopen s) :
    Tendsto (fun i => (P i : Measure X).real s) L (𝓝 ((μ : Measure X).real s)) := by
  exact (NNReal.continuous_coe.tendsto (μ s)).comp
    (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hP hs)

theorem product_limit_variance {X I : Type} [MeasurableSpace X] [TopologicalSpace X]
    [SecondCountableTopology X] [PseudoMetrizableSpace X] [OpensMeasurableSpace X]
    [HasOuterApproxClosed (X × X)] {L : Filter I} [L.NeBot]
    {P : I → ProbabilityMeasure X} {μ : ProbabilityMeasure X} (hP : Tendsto P L (𝓝 μ))
    {C D : Set (X × X)} (hC : IsClopen C) (hD : IsClopen D)
    (hbound : ∀ᶠ i in L,
      2*((P i).prod (P i) : Measure (X × X)).real C *
        (1 - ((P i).prod (P i) : Measure (X × X)).real C) ≤
          64*((P i).prod (P i) : Measure (X × X)).real D) :
    2*(μ.prod μ : Measure (X × X)).real C * (1-(μ.prod μ : Measure (X × X)).real C) ≤
      64*(μ.prod μ : Measure (X × X)).real D := by
  have h : Tendsto (fun i => (P i).prod (P i)) L (𝓝 (μ.prod μ)) :=
    (ProbabilityMeasure.continuous_prod.tendsto (μ,μ)).comp (hP.prodMk_nhds hP)
  have h₁ := probabilityReal_limit_clopen h hC
  have h₂ := probabilityReal_limit_clopen h hD
  exact le_of_tendsto_of_tendsto
    ((tendsto_const_nhds.mul h₁).mul (tendsto_const_nhds.sub h₁))
    (tendsto_const_nhds.mul h₂) hbound

#print axioms paired_cylinder_clopen
#print axioms product_limit_variance
end ToralAbC.Nested.Descent.Shift.Paired.Native
