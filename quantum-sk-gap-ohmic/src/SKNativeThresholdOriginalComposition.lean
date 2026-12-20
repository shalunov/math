module
public import SKNativeThresholdFinalFromRows
public import SKNativeThresholdWindowMonotone

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped Topology Classical
namespace SKCold

theorem actual_canonical_threshold_given_physical_rows_and_scalar_exclusion
    (μ : ℝ→Measure PathP) [∀ r, IsProbabilityMeasure (μ r)] (prior : RateFamily μ)
    (hOrd : ∀ r>1, OrderedLineMass (μ r))
    (hUpper : EnhancedLineInverse (μ (19/10)) (19/10))
    (hNo : ¬ (150069/100000 : ℝ)∈PhysicalCapRates μ) :
    let g := PhysicalCapThreshold μ
    PhysicalCapRates μ=Ici g ∧
    (150069/100000 : ℝ)<g ∧ g≤(19/10:ℝ) ∧ g<2 ∧
    lineMass (physicalLineLeast (μ g))=1 ∧
    ∀ r>g,lineMass (physicalLineLeast (μ r))<1 :=
  actual_canonical_threshold_from_rows μ prior
    (fun r hr=>originalContainingWindowSizeMono (prior r hr) hr) hOrd hUpper hNo

end SKCold
end
#print axioms SKCold.actual_canonical_threshold_given_physical_rows_and_scalar_exclusion
