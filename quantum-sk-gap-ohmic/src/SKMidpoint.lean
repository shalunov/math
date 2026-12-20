module
public import SKFoldedLaw
public import Mathlib.Probability.Moments.ComplexMGF

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ}
open ProbabilityTheory
variable {β : ℝ} {c : ℝ → ℝ} {ν ρ : Measure ℝ}

def midpointW (β x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(β/2)*x)/(1+Real.exp (-β*x)))

def halfTilt (β : ℝ) (ν : Measure ℝ) := ν.withDensity (midpointW β)
def bothTilt (β : ℝ) (ν : Measure ℝ) := halfTilt β ν + (halfTilt β ν).map Neg.neg

theorem midpoint_meas (β : ℝ) : Measurable (midpointW β) := by
  unfold midpointW;fun_prop

theorem midpoint_finite (β : ℝ) (ν : Measure ℝ) : ∀ᵐ x ∂ν, midpointW β x < ∞ :=
  Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

theorem midpoint_shift (β t x : ℝ) :
    (midpointW β x).toReal • Real.exp (t*x) =
    Real.exp (-(β/2-t)*x)/(1+Real.exp (-β*x)) := by
  rw [midpointW,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,div_mul_eq_mul_div,
    ← Real.exp_add,show -(β/2)*x+t*x = -(β/2-t)*x by ring]

theorem tilt_integrable (h : FoldedLaw β c ν) {t : ℝ} (ht : t ≤ β/2) :
    Integrable (fun x => Real.exp (t*x)) (halfTilt β ν) := by
  have := h.prob
  rw [halfTilt,integrable_withDensity_iff_integrable_smul' (midpoint_meas _) (midpoint_finite _ _)]
  simp_rw [midpoint_shift]
  refine (integrable_const (1:ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [h.support] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),div_le_iff₀ (by positivity),one_mul]
  exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sub_nonneg.mpr ht)) hx)).trans (le_add_of_nonneg_right (by positivity))

theorem half_finite (hb : 0 < β) (h : FoldedLaw β c ν) : IsFiniteMeasure (halfTilt β ν) := by
  have e := tilt_integrable h (t := 0) (half_pos hb).le
  simp only [zero_mul,Real.exp_zero] at e
  exact (integrable_const_iff_isFiniteMeasure one_ne_zero).mp e

theorem both_finite (hb : 0 < β) (h : FoldedLaw β c ν) : IsFiniteMeasure (bothTilt β ν) := by
  have := half_finite hb h
  unfold bothTilt
  infer_instance

theorem tilt_mgf (h : FoldedLaw β c ν) {t : ℝ} (ht : t ∈ Ioo (-(β/2)) (β/2)) :
    t ∈ integrableExpSet id (bothTilt β ν) ∧ mgf id (bothTilt β ν) t = c (β/2-t) := by
  have a := tilt_integrable h ht.2.le
  have b := tilt_integrable h (t := -t) (by linarith [ht.1])
  have m : Measurable (fun x : ℝ => Real.exp (t*x)) := by fun_prop
  have l : Integrable (fun x : ℝ => Real.exp (t*x)) ((halfTilt β ν).map Neg.neg) := by
    rw [integrable_map_measure m.aestronglyMeasurable measurable_neg.aemeasurable]
    simpa only [Function.comp_def,mul_neg,neg_mul] using b
  refine ⟨a.add_measure l,?_⟩
  change (∫ x, Real.exp (t*x) ∂bothTilt β ν) = _
  rw [bothTilt,integral_add_measure a l,integral_map measurable_neg.aemeasurable
    m.aestronglyMeasurable]
  simp_rw [mul_neg,← neg_mul]
  have j := integrable_withDensity_iff_integrable_smul' (midpoint_meas β) (midpoint_finite β ν)
    (g := fun x => Real.exp (t*x))
  have k := integrable_withDensity_iff_integrable_smul' (midpoint_meas β) (midpoint_finite β ν)
    (g := fun x => Real.exp (-t*x))
  rw [halfTilt,integral_withDensity_eq_integral_toReal_smul (midpoint_meas _) (midpoint_finite _ _),
    integral_withDensity_eq_integral_toReal_smul (midpoint_meas _) (midpoint_finite _ _),
    ← integral_add (j.mp a) (k.mp b),h.value _ ⟨by linarith [ht.2],by linarith [ht.1]⟩]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [midpoint_shift,← add_div,thermal,show β/2- -t=β-(β/2-t) by ring]

-- REPORTS
end SK
end
end
#check SK.midpoint_meas
#print axioms SK.midpoint_meas
#check SK.midpoint_finite
#print axioms SK.midpoint_finite
#check SK.midpoint_shift
#print axioms SK.midpoint_shift
#check SK.tilt_integrable
#print axioms SK.tilt_integrable
#check SK.half_finite
#print axioms SK.half_finite
#check SK.both_finite
#print axioms SK.both_finite
#check SK.tilt_mgf
#print axioms SK.tilt_mgf
