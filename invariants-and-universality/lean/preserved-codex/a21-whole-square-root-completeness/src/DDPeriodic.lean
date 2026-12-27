import DDObstruction
import Mathlib.MeasureTheory.Measure.Prokhorov
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel DualGauge Decoration
open scoped Classical


def shiftTo (x : Tape Letter) (p : ℤ) : Tape Letter := fun i => x (p+i)

theorem shift_step (x : Tape Letter) (p : ℤ) : step (shiftTo x p) = shiftTo x (p+1) := by
  funext i
  unfold step shiftTo
  congr 1
  omega

theorem shift_cycle (w : List Letter) : shiftTo (cyclic w) w.length = shiftTo (cyclic w) 0 := by
  funext i
  simp [shiftTo,cyclic]

theorem step_continuous : Continuous (step : Tape Letter → Tape Letter) :=
  continuous_pi fun i => continuous_apply (i+1)

variable [MeasurableSpace Letter] [BorelSpace Letter]

def rowLaw (w : List Letter) (hw : 0 < w.length) : ProbabilityMeasure (Tape Letter) :=
  ⟨(w.length:ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range w.length, Measure.dirac (shiftTo (cyclic w) i),
    ⟨by
      rw [Measure.smul_apply,Measure.finsetSum_apply,smul_eq_mul]
      simpa using ENNReal.inv_mul_cancel (show (w.length:ℝ≥0∞) ≠ 0 by positivity)
        (ENNReal.natCast_ne_top w.length)⟩⟩

theorem row_eval (w : List Letter) (hw : 0 < w.length) (S : Set (Tape Letter)) :
    ((rowLaw w hw : Measure (Tape Letter)) S).toReal =
      (w.length:ℝ)⁻¹ * ∑ i ∈ Finset.range w.length,
        if shiftTo (cyclic w) i ∈ S then (1:ℝ) else 0 := by
  change (( (w.length:ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range w.length,
    Measure.dirac (shiftTo (cyclic w) i) : Measure (Tape Letter)) S).toReal = _
  rw [Measure.smul_apply,Measure.finsetSum_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_inv,ENNReal.toReal_natCast,ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : shiftTo (cyclic w) i ∈ S <;> simp [Measure.dirac_apply, h]

theorem row_stationary (w : List Letter) (hw : 0 < w.length) :
    (rowLaw w hw).map step = rowLaw w hw := by
  let f (i : ℕ) := Measure.dirac (shiftTo (cyclic w) i)
  have h0 : f w.length = f 0 := by simp [f,shift_cycle]
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  change Measure.map step ((w.length:ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range w.length, f i) = _
  rw [Measure.map_smul _ step_continuous.measurable.aemeasurable,
      Measure.map_finset_sum step_continuous.measurable.aemeasurable]
  change _ = (w.length:ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range w.length, f i
  congr 1
  have hs (i : ℕ) : (f i).map step = f (i+1) := by
    simp only [f, Measure.map_dirac,shift_step,Nat.cast_add,Nat.cast_one]
  simp_rw [hs]
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  rw [hk] at h0 ⊢
  rw [Finset.sum_range_succ, Finset.sum_range_succ' f,h0]


end ToralAbC.Nested.Descent.Shift.Paired
