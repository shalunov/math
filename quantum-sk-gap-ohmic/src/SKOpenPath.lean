module
public import SKTube

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator
namespace SK

variable {n : ℕ}
def arcWeight (d : Cube n → ℝ) (Γ β : ℝ) (x y : Cube n) (k : ℕ) (w : Tape n k) :=
  ENNReal.ofReal (if finish x k w = y then dyWeight d Γ β 0 x k w else 0)

def openBatch (d : Cube n → ℝ) (Γ β : ℝ) (x y : Cube n) (k : ℕ) :=
  ((baseTape n β k).withDensity (arcWeight d Γ β x y k)).map (record x k)

def openStart (d : Cube n → ℝ) (Γ β : ℝ) (x y : Cube n) := Measure.sum (openBatch d Γ β x y)

theorem arc_meas (d : Cube n → ℝ) (Γ β : ℝ) (x y : Cube n) (k : ℕ) :
    Measurable (arcWeight d Γ β x y k) :=
  (Measurable.ite (measurableSet_eq_fun (jump_meas x k) measurable_const)
    (density_meas d Γ β x k (r := fun _ : Tape n k => 0) (z := id)
      measurable_const measurable_id) measurable_const).ennreal_ofReal

variable (d : Cube n → ℝ) {Γ β : ℝ} (hg : 0 ≤ Γ) (hb : 0 ≤ β)
include hg

theorem openBatch_eval (β : ℝ) (x y : Cube n) (k : ℕ) (w : Tape n k) (m : Plan n) :
    (arcWeight d Γ β x y k w).toReal • observe (trajectory x k w) m =
      ray d Γ β 0 x y m k w := by
  rw [arcWeight,ray,Complex.real_smul]
  split
  · rw [ENNReal.toReal_ofReal (density_nn hg d β 0 x k w)]
  · simp

theorem openBatch_mark (β : ℝ) (x y : Cube n) (k : ℕ) (m : Plan n) :
    (∫ p, observe (spinPath p) m ∂openBatch d Γ β x y k) = layer d Γ β 0 x y m k := by
  rw [openBatch,integral_map (f := fun p => observe (spinPath p) m) (measurable_record x k).aemeasurable
    ((obs_meas m).comp spin_meas).aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (arc_meas d Γ β x y k)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun w => openBatch_eval d hg β x y k w m)

include hb

theorem openBatch_finite (x y : Cube n) (k : ℕ) : IsFiniteMeasure (openBatch d Γ β x y k) := by
  apply (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1:ℂ) ≠ 0)).mp
  rw [openBatch,integrable_map_measure aestronglyMeasurable_const
    (measurable_record x k).aemeasurable,
    integrable_withDensity_iff_integrable_smul' (arc_meas d Γ β x y k)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact (ray_int d Γ hb x y [] k (z := id) measurable_id).congr
    (Eventually.of_forall fun w => (openBatch_eval d hg β x y k w []).symm)

theorem arc_mass_series (x y : Cube n) :
    HasSum (fun k => (openBatch d Γ β x y k).real univ) (markedM d Γ β 0 [] x y).re := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun _ => measureReal_nonneg) _).mpr
  refine ((Complex.continuous_re.tendsto _).comp
    (marked_series d Γ β (s := 0) le_rfl x y (m := []) hb)).congr' ?_
  filter_upwards with k
  simp only [Function.comp_apply,truncDy,Complex.re_sum]
  apply sum_congr rfl
  intro b _
  have := openBatch_finite d hg hb x y b
  rw [← openBatch_mark d hg,show (fun p : History n => observe (spinPath p) []) =
    fun _ => (1:ℂ) from rfl,integral_const,Complex.real_smul,mul_one,Complex.ofReal_re]

theorem open_finite (x y : Cube n) : IsFiniteMeasure (openStart d Γ β x y) := by
  apply (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1:ℝ) ≠ 0)).mp
  rw [openStart,integrable_sum_measure_iff]
  constructor
  · intro k
    have := openBatch_finite d hg hb x y k
    exact integrable_const _
  · simpa only [norm_one,integral_const,smul_eq_mul,mul_one] using
      (arc_mass_series d hg hb x y).summable

-- REPORTS
end SK
end
end
#check SK.arc_meas
#print axioms SK.arc_meas
#check SK.openBatch_eval
#print axioms SK.openBatch_eval
#check SK.openBatch_mark
#print axioms SK.openBatch_mark
#check SK.openBatch_finite
#print axioms SK.openBatch_finite
#check SK.arc_mass_series
#print axioms SK.arc_mass_series
#check SK.open_finite
#print axioms SK.open_finite
