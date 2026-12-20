module
public import SKNativePhysicalEnhancedLine
public import SKNativeQualitativeThreshold

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped ENNReal Classical
namespace SKCold

theorem original_canonical_cap_at_one_point_nine {μ : Measure PathP} [IsProbabilityMeasure μ]
    (prior : RateP (19/10) μ) :
    CappedPhysicalLine μ ∧ lineMass (physicalLineLeast μ)≤570/613 := by
  let h := original_enhanced_line_inverse prior (by norm_num : (1:ℝ)<19/10)
  exact ⟨physical_cap_at_upper_test_rate prior h,(physical_mass_at_upper_test_rate prior h).2⟩

theorem original_canonical_threshold_sharp_from_lower_exclusion
    (μ : ℝ→Measure PathP) [∀ r,IsProbabilityMeasure (μ r)] (prior : RateFamily μ)
    (hNo : ¬(150069/100000:ℝ)∈PhysicalCapRates μ) :
    let g := PhysicalCapThreshold μ
    PhysicalCapRates μ=Ici g ∧ (150069/100000:ℝ)<g ∧ g≤(19/10:ℝ) ∧ g<2 ∧
    lineMass (physicalLineLeast (μ g))=1 ∧
    ∀ r>g,lineMass (physicalLineLeast (μ r))<1 :=
  actual_canonical_threshold_from_enhanced_and_exclusion μ prior
    (original_enhanced_line_inverse (prior (19/10) (by norm_num)) (by norm_num)) hNo

/-- The strict 1.9 physical test gains an open margin on its left by
the already checked dilation and ordered comparison. No sharp lower
exclusion is needed for this stronger upper inequality. -/
theorem original_canonical_threshold_strict_upper_test
    (μ : ℝ→Measure PathP) [∀ r,IsProbabilityMeasure (μ r)] (prior : RateFamily μ) :
    PhysicalCapThreshold μ<(19/10:ℝ) := by
  let b : ℝ := 19/10
  have hb : 1<b := by norm_num [b]
  have h := original_canonical_cap_at_one_point_nine (μ:=μ b) (prior b (zero_lt_one.trans hb))
  obtain ⟨r,hr₁,hrb,hr⟩ := physical_cap_strict_opens_left_by_dilation μ prior
    (fun r hp=>originalContainingWindowSizeMono (prior r hp) hp)
    (fun r hp=>actual_ordered_line_mass (prior r (zero_lt_one.trans hp)) hp) hb
    h.1.1 (h.2.trans_lt (by norm_num))
  have hMem : r∈PhysicalCapRates μ := ⟨zero_lt_one.trans hr₁,hr⟩
  rw [(original_actual_qualitative_canonical_threshold_numeric μ prior).1] at hMem
  exact (show PhysicalCapThreshold μ≤r from hMem).trans_lt hrb

end SKCold
end
#print axioms SKCold.original_canonical_cap_at_one_point_nine
#print axioms SKCold.original_canonical_threshold_sharp_from_lower_exclusion
#print axioms SKCold.original_canonical_threshold_strict_upper_test
