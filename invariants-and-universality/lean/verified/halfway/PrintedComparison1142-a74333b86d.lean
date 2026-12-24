module
public import PrintedComparisonCounterexample
public import PrintedComparisonMarkedIsometry
@[expose] public section
open Set Function MeasureTheory Filter
open scoped Cardinal ENNReal NNReal Topology
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
noncomputable section
open InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
universe u
variable {X W : Type u} {Y I J : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Y]

/-- Edition IX, Theorem 11.4.2 (Comparison). The one-point-base strictness
example is separately formalized as printed_11_4_2_cumulative_counts_not_complete. -/
theorem printed_11_4_2_comparison [Nonempty I] [Nonempty J]
    (G : I→Measure X) (H : J→Measure W)
    [∀ i,IsFiniteMeasure (G i)] [∀ j,IsFiniteMeasure (H j)]
    {p : X→Y} {q : W→Y} (mp : Measurable p) (mq : Measurable q)
    (μ : Measure Y) [IsFiniteMeasure μ]
    (hm : ∀ i,(G i).map p=μ) (ht : ∀ j,(H j).map q=μ)
    (hFull : GeneratedCompleteLiftFamily G p μ) (hFullH : GeneratedCompleteLiftFamily H q μ)
    (bG cG bH cH : Cardinal.{u}→Y→Cardinal.{u})
    (hbG : PrintedExactTypeFields p G μ bG) (hcG : PrintedTailFields p G μ cG)
    (hbH : PrintedExactTypeFields q H μ bH) (hcH : PrintedTailFields q H μ cH) :
    ((∀ τ,∀ᵐ x∂μ,cG τ x≤cH τ x)↔Nonempty (ActualMarkedPositiveSplit G H p q)) ∧
    ((∀ τ,∀ᵐ x∂μ,cG τ x≤cH τ x)↔∃ T : I→Measure W,MarkedIsometricLawFamily G H p q μ T) ∧
    ((∀ τ,∀ᵐ x∂μ,bG τ x≤bH τ x)↔Nonempty (ActualMarkedOntoBand G H p q)) ∧
    ((∀ τ,∀ᵐ x∂μ,bG τ x≤bH τ x)↔∃ T : I→Measure W,MarkedIsometricLawFamily G H p q μ T ∧
      finiteConvexFace (actualLiftSet H q μ) (Set.range T)) ∧
    ((∀ τ,bG τ=ᵐ[μ] bH τ)↔∃ T : I→Measure W,MarkedIsometricLawFamily G H p q μ T ∧
      Set.range T=actualLiftSet H q μ) :=
  ⟨printed_11_4_2_c_iff_split mp mq μ hm ht cG cH hcG hcH,
   printed_11_4_2_c_iff_marked_isometric_laws mp mq μ hm ht hFull cG cH hcG hcH,
   printed_11_4_2_b_iff_onto_band mp mq hm ht bG bH hbG hbH,
   printed_11_4_2_b_iff_face mp mq μ hm ht hFull bG bH hbG hbH,
   printed_11_4_2_b_classifies_marked_isometry mp mq μ hm ht hFull hFullH bG bH hbG hbH⟩

#print axioms printed_11_4_2_comparison
#print axioms printed_11_4_2_cumulative_counts_not_complete
end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
