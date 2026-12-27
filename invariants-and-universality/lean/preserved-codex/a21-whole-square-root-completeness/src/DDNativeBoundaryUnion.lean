import DDNativeTorusArea
import DDNativeLabels
set_option warningAsError true
open MeasureTheory Set Filter
namespace ToralAbC.Nested.DualGauge.Native
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
theorem total_boundary_bound {ι : Type} [Countable ι] (A B : ι → Set X) (ε : ℝ)
    (he : 0 ≤ ε) (hA : ∀ i, MeasurableSet (A i))
    (hpair : Pairwise (Function.onFun Disjoint A))
    (h : ∀ i, (μ (A i \ B i)).toReal ≤ (4*ε)*(μ (A i)).toReal) :
    μ (⋃ i, A i \ B i) ≤ ENNReal.ofReal (4*ε) := by
  have he' : 0 ≤ 4*ε := by positivity
  have hp (i : ι) : μ (A i \ B i) ≤ ENNReal.ofReal (4*ε) * μ (A i) := by
    have H := ENNReal.ofReal_le_ofReal (h i)
    rw [ENNReal.ofReal_mul he', ENNReal.ofReal_toReal (measure_ne_top μ _),
      ENNReal.ofReal_toReal (measure_ne_top μ _)] at H
    exact H
  calc
    _ ≤ ∑' i, μ (A i \ B i) := measure_iUnion_le _
    _ ≤ ∑' i, ENNReal.ofReal (4*ε) * μ (A i) := ENNReal.tsum_le_tsum hp
    _ = ENNReal.ofReal (4*ε) * μ (⋃ i, A i) := by rw [ENNReal.tsum_mul_left, measure_iUnion hpair hA]
    _ ≤ ENNReal.ofReal (4*ε) := by
      have hU : μ (⋃ i, A i) ≤ 1 := (measure_mono (subset_univ _)).trans (by simp)
      exact mul_le_of_le_one_right (by positivity) hU
#print axioms total_boundary_bound
end ToralAbC.Nested.DualGauge.Native

