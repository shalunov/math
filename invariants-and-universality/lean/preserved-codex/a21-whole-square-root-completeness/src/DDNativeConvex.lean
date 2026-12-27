import DDNativeMixedRows
import Mathlib.MeasureTheory.Measure.WithDensity

noncomputable section
open Function Set MeasureTheory Filter Topology
open scoped ENNReal symmDiff Classical
namespace ToralAbC.Nested.Descent.Shift.Paired.Native

def mixt {I X : Type} [Fintype I] [MeasurableSpace X] (w : I → ℝ≥0∞)
    (hw : ∑ i, w i = 1) (P : I → ProbabilityMeasure X) : ProbabilityMeasure X :=
  ⟨∑ i, w i • (P i : Measure X), ⟨by rw [Measure.finsetSum_apply]; simpa using hw⟩⟩

theorem wt_le {I : Type} [Fintype I] {w : I → ℝ≥0∞} (hw : ∑ i, w i = 1) (i : I) :
    w i ≤ 1 := by
  rw [←hw]
  exact Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i)

theorem mixt_product_real {I J X Y : Type} [Fintype I] [Fintype J] [MeasurableSpace X] [MeasurableSpace Y]
    (u : I → ℝ≥0∞) (hu : ∑ i, u i = 1) (P : I → ProbabilityMeasure X)
    (w : J → ℝ≥0∞) (hw : ∑ j, w j = 1) (Q : J → ProbabilityMeasure Y)
    (S : Set (X × Y)) :
    ((mixt u hu P).prod (mixt w hw Q) : Measure (X × Y)).real S =
      ∑ z : I × J, (u z.1).toReal*(w z.2).toReal*((P z.1).prod (Q z.2) : Measure (X × Y)).real S := by
  rw [ProbabilityMeasure.toMeasure_prod]
  change ((∑ i, u i • (P i : Measure X)).prod (∑ j, w j • (Q j : Measure Y))).real S = _
  rw [← Measure.sum_fintype,← Measure.sum_fintype,Measure.prod_sum,Measure.sum_fintype]
  simp_rw [Measure.prod_smul_left,Measure.prod_smul_right]
  simp only [Measure.real,Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul,ProbabilityMeasure.toMeasure_prod]
  rw [ENNReal.toReal_sum]
  · simp only [ENNReal.toReal_mul,mul_assoc]
  · intro z _
    exact ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (wt_le hu z.1))
      (ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (wt_le hw z.2)) (measure_ne_top _ _))

theorem wt_real_sum {I : Type} [Fintype I] {w : I → ℝ≥0∞} (hw : ∑ i, w i = 1) :
    ∑ i, (w i).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun i _ => ne_top_of_le_ne_top ENNReal.one_ne_top (wt_le hw i)),
    hw, ENNReal.toReal_one]

theorem wt_prod_sum {I J : Type} [Fintype I] [Fintype J]
    {u : I → ℝ≥0∞} {w : J → ℝ≥0∞} (hu : ∑ i, u i=1) (hw : ∑ j, w j=1) :
    ∑ z : I × J, (u z.1).toReal*(w z.2).toReal = 1 := by
  rw [Fintype.sum_prod_type]
  change (∑ i : I, ∑ j : J, (u i).toReal * (w j).toReal) = 1
  rw [←Finset.sum_mul_sum,wt_real_sum hu,wt_real_sum hw,one_mul]

theorem weighted_interval {I : Type} [Fintype I] {u : I → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hw : ∑ i, u i = 1) {f : I → ℝ} {a b : ℝ} (ha : ∀ i, a ≤ f i) (hb : ∀ i, f i ≤ b) :
    a ≤ ∑ i, u i * f i ∧ (∑ i, u i * f i) ≤ b := by
  constructor
  · have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left (ha i) (hu i))
    rwa [← Finset.sum_mul,hw,one_mul] at h
  · have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left (hb i) (hu i))
    rwa [← Finset.sum_mul,hw,one_mul] at h

#print axioms mixt_product_real
end ToralAbC.Nested.Descent.Shift.Paired.Native
