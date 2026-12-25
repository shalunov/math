module
public import IU1183MapSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set
@[expose] public section
open MeasureTheory Set
open scoped Classical
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
set_option maxHeartbeats 600000

/-- Wherever the winning label differs from the prescribed label, at least
one quarter of the weight must disagree. Integrate against the finite base. -/
theorem vote_bound {X J I : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (s : Finset I) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1)
    (f : I → LabelFn X J) (g y : LabelFn X J)
    (hv : ∀ x, 3/4 < ∑ i ∈ s, (if (f i).val x = y.val x then w i else 0) → g.val x = y.val x)
    (ε : ℝ) (he : ∀ i, 0 < w i → dist (mkLabel μ (f i)) (mkLabel μ y) ≤ ε) :
    dist (mkLabel μ g) (mkLabel μ y) ≤ 4 * ε := by
  let D (z : LabelFn X J) := {x | z.val x ≠ y.val x}
  let F (i : I) := (D (f i)).indicator (fun _ => w i)
  let G := (D g).indicator (fun _ => (1:ℝ))
  have hf (i : I) (_ : i ∈ s) : Integrable (F i) μ :=
    (integrable_const (w i)).indicator ((f i).meas_ne y)
  have hg : Integrable G μ := (integrable_const (1:ℝ)).indicator (g.meas_ne y)
  have hpoint (x : X) : G x ≤ 4 * ∑ i ∈ s, F i x := by
    by_cases hx : x ∈ D g
    · rw [show G x = 1 from Set.indicator_of_mem hx _]
      have ha := le_of_not_gt (mt (hv x) hx)
      have eq : (∑ i ∈ s, (if (f i).val x = y.val x then w i else 0)) +
          (∑ i ∈ s, F i x) = 1 := by
        rw [← Finset.sum_add_distrib,← hs]
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : (f i).val x = y.val x
        · have hn : x ∉ D (f i) := fun hn => hn h
          rw [ite_eq_left h,show F i x = 0 from Set.indicator_of_notMem hn _,add_zero]
        · have hn : x ∈ D (f i) := h
          rw [ite_eq_right h,show F i x = w i from Set.indicator_of_mem hn _,zero_add]
      linarith
    · rw [show G x = 0 from Set.indicator_of_notMem hx _]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
        Set.indicator_nonneg (fun _ _ => hw i) _)
  have hineq := integral_mono hg ((integrable_finsetSum s hf).const_mul (4:ℝ)) hpoint
  have hval (z : LabelFn X J) (r : ℝ) :
      (∫ x, (D z).indicator (fun _ => r) x ∂μ) = dist (mkLabel μ z) (mkLabel μ y) * r := by
    rw [integral_indicator_const r (z.meas_ne y), smul_eq_mul,dist_mkLabel]
  change (∫ x, (D g).indicator (fun _ => (1:ℝ)) x ∂μ) ≤ (∫ x, 4 * ∑ i ∈ s, F i x ∂μ) at hineq
  rw [hval,mul_one,integral_const_mul,integral_finsetSum s hf] at hineq
  refine hineq.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  calc
    (∑ i ∈ s, ∫ x, F i x ∂μ) ≤ ∑ i ∈ s, ε * w i := by
      apply Finset.sum_le_sum
      intro i _
      rw [show (∫ x, F i x ∂μ) = _ from hval (f i) (w i)]
      rcases (hw i).eq_or_lt with h | h
      · rw [← h,mul_zero,mul_zero]
      · exact mul_le_mul_of_nonneg_right (he i h) (hw i)
    _ = ε := by rw [← Finset.mul_sum,hs,mul_one]

#print axioms vote_bound
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
