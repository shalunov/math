module

public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.Ring

/-! The scalar L² parallelogram identity via integration; this uses no
Hilbert-operator infrastructure. -/

public section
open scoped ENNReal
open Filter MeasureTheory

namespace InvariantsUniversality.Transport.FiniteObservable

variable {D : Type*} [MeasurableSpace D] {ρ : Measure D}

private theorem scalarLp_sq_integrable (f : Lp ℝ 2 ρ) : Integrable (fun z => f z ^ 2) ρ := by
  have hpow : MemLp (fun z => ‖f z‖ ^ (2 : ℝ)) 1 ρ := by
    simpa using (Lp.memLp f).norm_rpow (by norm_num) (by norm_num)
  have hi := memLp_one_iff_integrable.mp hpow
  refine hi.congr (Eventually.of_forall fun z => ?_)
  change ‖f z‖ ^ (2 : ℝ) = f z ^ 2
  simp only [← @Nat.cast_two ℝ, Real.rpow_natCast, Real.norm_eq_abs, sq_abs]

/-- Squared scalar L² norm as a Bochner integral of squares. -/
theorem scalarLp_norm_sq (f : Lp ℝ 2 ρ) : ‖f‖ ^ 2 = ∫ z, f z ^ 2 ∂ρ := by
  have h_two : (2 : ℝ≥0∞).toReal = 2 := by simp
  rw [integral_eq_lintegral_of_nonneg_ae,
    Lp.norm_def, ← ENNReal.toReal_pow, ENNReal.toReal_eq_toReal_iff'
      (ENNReal.pow_ne_top (Lp.eLpNorm_ne_top f)) _]
  · rw [← ENNReal.rpow_natCast, eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable f), eLpNorm', ← ENNReal.rpow_mul, one_div, h_two]
    norm_num only [inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
    apply lintegral_congr
    intro z
    rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg (f z)) 2,
      Real.norm_eq_abs, sq_abs]
  · exact ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => sq_nonneg (f z))).mp
      (scalarLp_sq_integrable f).2).ne
  · exact Eventually.of_forall fun _ => sq_nonneg _
  · exact (scalarLp_sq_integrable f).aestronglyMeasurable

/-- The norm identity needed for the midpoint argument on scalar L². -/
theorem scalarLp_parallelogram (f g : Lp ℝ 2 ρ) :
    ‖f + g‖ ^ 2 + ‖f - g‖ ^ 2 = 2 * (‖f‖ ^ 2 + ‖g‖ ^ 2) := by
  simp only [scalarLp_norm_sq]
  rw [← integral_add (scalarLp_sq_integrable (f + g)) (scalarLp_sq_integrable (f - g)),
    ← integral_add (scalarLp_sq_integrable f) (scalarLp_sq_integrable g), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add f g, Lp.coeFn_sub f g] with z ha hs
  simp only [ha, hs, Pi.add_apply, Pi.sub_apply]
  ring

end InvariantsUniversality.Transport.FiniteObservable

