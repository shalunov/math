module
public import SKNativeEnhancedThresholdJoins
public import SKNativeThresholdActualTwo
public import SKColdOriginalStrictLowerRate

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped ENNReal Classical
namespace SKCold

/-- Both strict bounds use the actual original one-site line. The
elementary lower endpoint is not the numerical 1.50069 Ward endpoint. -/
theorem original_canonical_strict_threshold_interval
    (μ : ℝ→Measure PathP) [∀ r,IsProbabilityMeasure (μ r)] (prior : RateFamily μ) :
    let g := PhysicalCapThreshold μ
    PhysicalCapRates μ=Ici g ∧ 1<strictLowerCanonicalRate ∧ strictLowerCanonicalRate<g ∧
    g<(19/10:ℝ) ∧ lineMass (physicalLineLeast (μ g))=1 ∧
    ∀ r>g,lineMass (physicalLineLeast (μ r))<1 := by
  let b : ℝ := 19/10
  let q := strictLowerCanonicalRate
  have hq : 1<q := strictLower_constants.2.2.2.2.1
  have hb : 0<b := by norm_num [b]
  have hU : b∈PhysicalCapRates μ := ⟨hb,(original_canonical_cap_at_one_point_nine (prior b hb)).1⟩
  have hq0 := zero_lt_one.trans hq
  have hNo : ¬q∈PhysicalCapRates μ := fun h=>
    original_strict_no_cap_near_one (prior q hq0) hq0 le_rfl h.2
  obtain ⟨hI,hLow,_,hSat,hAbove⟩ :=
    actual_canonical_threshold_from_test_pair μ prior hq hU hNo
  exact ⟨hI,hq,hLow,original_canonical_threshold_strict_upper_test μ prior,hSat,hAbove⟩

end SKCold
end
#print axioms SKCold.original_canonical_strict_threshold_interval
