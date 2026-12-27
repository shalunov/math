import DDNativeDeepVariance
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.WithDensity

noncomputable section
open Function Filter Set MeasureTheory Equiv
open scoped ENNReal symmDiff
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel DualGauge Decoration Native
open scoped Classical

def uniformPush {X Y : Type} [Fintype X] [MeasurableSpace Y] (f : X → Y) : Measure Y :=
  (Fintype.card X:ℝ≥0∞)⁻¹ • Measure.sum fun x => Measure.dirac (f x)

theorem uniform_product_eval {X Y A B : Type} [Fintype X] [Fintype Y]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    (p : X → A) (q : Y → B) (S : Set (A × B)) :
    ((uniformPush p).prod (uniformPush q)).real S =
      mean (fun z : X × Y => if (p z.1,q z.2) ∈ S then (1:ℝ) else 0) := by
  unfold uniformPush
  rw [Measure.prod_smul_left,Measure.prod_smul_right,Measure.prod_sum]
  simp_rw [Measure.dirac_prod_dirac]
  rw [Measure.sum_fintype]
  simp only [Measure.real,Measure.smul_apply,Measure.finsetSum_apply,smul_eq_mul,
    ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast]
  rw [ENNReal.toReal_sum (fun z _ => measure_ne_top (Measure.dirac (p z.1,q z.2)) _)]
  simp only [Measure.dirac_apply,Set.indicator_apply,Pi.one_apply,mean,Fintype.card_prod,Nat.cast_mul,mul_inv_rev]
  have H : (∑ z : X × Y, (if (p z.1,q z.2) ∈ S then (1:ℝ≥0∞) else 0).toReal) =
      ∑ z : X × Y, if (p z.1,q z.2) ∈ S then (1:ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro z _
    by_cases h : (p z.1,q z.2) ∈ S <;> simp [h]
  rw [H]
  ring

variable (T : Trees) (e : Tolerances)
variable [MeasurableSpace Letter]

def stageTape (k : Nat) (j : Row T k) (i : Fin (angleAt T e k).q) : Int → Letter :=
  fun t => cyclicRaw (twisted T e k j) ((i.val:Nat)+t)

theorem original_stage_uniform (j : ∀ n, Row T n) (k : Nat) :
    (levels T e j k : Measure (Int → Letter)) = uniformPush (stageTape T e k (j k)) := by
  unfold levels rowLaw uniformPush
  rw [Measure.sum_fintype,Fintype.card_fin]
  change ((twisted T e k (j k)).length:ℝ≥0∞)⁻¹ • _ = _
  rw [size_twisted]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  rfl

variable [BorelSpace Letter]

theorem original_product_eval (j : ∀ n, Row T n) (k : Nat) (S : Set (TapePair Letter)) :
    ((levels T e j k).prod (levels T e j k) : Measure (TapePair Letter)).real S =
      mean (fun z : Fin (angleAt T e k).q × Fin (angleAt T e k).q =>
        eventScore S (stageTape T e k (j k) z.1,stageTape T e k (j k) z.2)) := by
  rw [ProbabilityMeasure.toMeasure_prod,original_stage_uniform,uniform_product_eval]
  rfl

#print axioms original_product_eval
end ToralAbC.Nested.Descent.Shift.Paired
