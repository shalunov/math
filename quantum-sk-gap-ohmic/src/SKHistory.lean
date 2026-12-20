module
public import SKSeries

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator
namespace SK

variable {n : ℕ}
/-- The jump record is retained, including pairs of flips that restore a sign. -/
structure History (n : ℕ) where
  start : Cube n
  count : ℕ
  tape : Tape n count

def record (x : Cube n) (k : ℕ) (w : Tape n k) : History n := ⟨x,k,w⟩

instance historySpace (n : ℕ) : MeasurableSpace (History n) :=
  ⨅ x : Cube n, ⨅ k : ℕ, (tapeSpace n k).map (record x k)

def spinPath (p : History n) := trajectory p.start p.count p.tape

def closedWeight (d : Cube n → ℝ) (Γ β : ℝ) (x : Cube n) (k : ℕ) (w : Tape n k) :=
  ENNReal.ofReal (if finish x k w = x then dyWeight d Γ β 0 x k w else 0)

def batch (d : Cube n → ℝ) (Γ β : ℝ) (x : Cube n) (k : ℕ) :=
  ((baseTape n β k).withDensity (closedWeight d Γ β x k)).map (record x k)

def fromStart (d : Cube n → ℝ) (Γ β : ℝ) (x : Cube n) := Measure.sum (batch d Γ β x)

def loopMass (d : Cube n → ℝ) (Γ β : ℝ) := Measure.sum (fromStart d Γ β)

def gibbsLoops (d : Cube n → ℝ) (Γ β : ℝ) :=
  ENNReal.ofReal ((partition (basis d Γ) β)⁻¹) • loopMass d Γ β

theorem measurable_record (x : Cube n) (k : ℕ) : Measurable (record x k) := by
  exact measurable_iff_le_map.mpr ((iInf_le _ x).trans (iInf_le _ k))

theorem histories {A : Type} [MeasurableSpace A] {F : History n → A}
    (h : ∀ x k, Measurable (fun w => F (record x k w))) : Measurable F := by
  intro u hu
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro x
  exact MeasurableSpace.measurableSet_iInf.mpr fun k => h x k hu

theorem spin_meas : Measurable (spinPath (n := n)) :=
  histories (fun x k => traj_meas x k)

theorem count_meas : Measurable (History.count (n := n)) :=
  histories (fun _ _ => measurable_const)

theorem closed_meas (d : Cube n → ℝ) (Γ β : ℝ) (x : Cube n) (k : ℕ) :
    Measurable (closedWeight d Γ β x k) :=
  (Measurable.ite (measurableSet_eq_fun (jump_meas x k) measurable_const)
    (density_meas d Γ β x k (r := fun _ : Tape n k => 0) (z := id)
      measurable_const measurable_id) measurable_const).ennreal_ofReal

variable (d : Cube n → ℝ) {Γ β : ℝ} (hg : 0 ≤ Γ) (hb : 0 ≤ β)
include hg

theorem batch_eval (β : ℝ) (x : Cube n) (k : ℕ) (w : Tape n k) (m : Plan n) :
    (closedWeight d Γ β x k w).toReal • observe (trajectory x k w) m =
      ray d Γ β 0 x x m k w := by
  rw [closedWeight,ray,Complex.real_smul]
  split
  · rw [ENNReal.toReal_ofReal (density_nn hg d β 0 x k w)]
  · simp

theorem batch_mark (β : ℝ) (x : Cube n) (k : ℕ) (m : Plan n) :
    (∫ p, observe (spinPath p) m ∂batch d Γ β x k) = layer d Γ β 0 x x m k := by
  rw [batch,integral_map (f := fun p => observe (spinPath p) m) (measurable_record x k).aemeasurable
    ((obs_meas m).comp spin_meas).aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (closed_meas d Γ β x k)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun w => batch_eval d hg β x k w m)

include hb

theorem batch_finite (x : Cube n) (k : ℕ) : IsFiniteMeasure (batch d Γ β x k) := by
  apply (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1:ℂ) ≠ 0)).mp
  rw [batch,integrable_map_measure aestronglyMeasurable_const
    (measurable_record x k).aemeasurable,
    integrable_withDensity_iff_integrable_smul' (closed_meas d Γ β x k)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact (ray_int d Γ hb x x [] k (z := id) measurable_id).congr
    (Eventually.of_forall fun w => (batch_eval d hg β x k w []).symm)

theorem jump_mass_series (x : Cube n) :
    HasSum (fun k => (batch d Γ β x k).real univ) (markedM d Γ β 0 [] x x).re := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun _ => measureReal_nonneg) _).mpr
  refine ((Complex.continuous_re.tendsto _).comp
    (marked_series d Γ β (s := 0) le_rfl x x (m := []) hb)).congr' ?_
  filter_upwards with k
  simp only [Function.comp_apply,truncDy,Complex.re_sum]
  apply sum_congr rfl
  intro b _
  have := batch_finite d hg hb x b
  rw [← batch_mark d hg,show (fun p : History n => observe (spinPath p) []) =
    fun _ => (1:ℂ) from rfl,integral_const,Complex.real_smul,mul_one,Complex.ofReal_re]

theorem start_finite (x : Cube n) : IsFiniteMeasure (fromStart d Γ β x) := by
  apply (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1:ℝ) ≠ 0)).mp
  rw [fromStart,integrable_sum_measure_iff]
  constructor
  · intro k
    have := batch_finite d hg hb x k
    exact integrable_const _
  · simpa only [norm_one,integral_const,smul_eq_mul,mul_one] using
      (jump_mass_series d hg hb x).summable

-- REPORTS
end SK
end
end
#check SK.measurable_record
#print axioms SK.measurable_record
#check SK.histories
#print axioms SK.histories
#check SK.spin_meas
#print axioms SK.spin_meas
#check SK.count_meas
#print axioms SK.count_meas
#check SK.closed_meas
#print axioms SK.closed_meas
#check SK.batch_eval
#print axioms SK.batch_eval
#check SK.batch_mark
#print axioms SK.batch_mark
#check SK.batch_finite
#print axioms SK.batch_finite
#check SK.jump_mass_series
#print axioms SK.jump_mass_series
#check SK.start_finite
#print axioms SK.start_finite
