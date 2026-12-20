module
public import SKThreeArcs

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ}

open Matrix
variable (d : Cube n → ℝ) {Γ β : ℝ} (hg : 0 ≤ Γ) (hb : 0 ≤ β)
include hg hb

theorem mg_batch_int (W : Window) (x : Cube n) (k : ℕ) :
    Integrable (mg W) (batch d Γ β x k) := by
  have q := batch_finite d hg hb x k
  refine (integrable_const (Real.exp (|W.u| * k))).mono' (mg_meas W).aestronglyMeasurable ?_
  unfold batch
  apply ae_map_iff (measurable_record x k).aemeasurable
    (measurableSet_le (mg_meas W).norm measurable_const) |>.mpr
  filter_upwards with w
  rw [Real.norm_of_nonneg (show 0 ≤ mg W (record x k w) from (Real.exp_pos _).le)]
  exact tiltK_bound W k w

omit hb in
theorem mg_batch (W : Window) (x : Cube n) (k : ℕ) :
    (↑(∫ p, mg W p ∂batch d Γ β x k):ℂ) = tiltedLayer d Γ β 0 x x W k := by
  rw [←integral_complex_ofReal,batch,integral_map (f := fun p => (mg W p:ℂ))
      (measurable_record x k).aemeasurable
      (Complex.continuous_ofReal.measurable.comp (mg_meas W)).aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (closed_meas d Γ β x k)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with w
  rw [tiltedRay,← batch_eval d hg β x k w [],Complex.real_smul,Complex.real_smul,
    observe,mul_one,mul_comm]
  rfl

omit hb in
theorem count_start (W : Window) {a b l m : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (ht : b ≤ β)
    (f : Flat Γ W 0 a l) (g : Flat Γ W a b m) (h : Flat Γ W b β l) (x : Cube n) :
    Integrable (mg W) (fromStart d Γ β x) ∧
    (↑(∫ p, mg W p ∂fromStart d Γ β x):ℂ) = triM d β a b l m x x := by
  have hb := ha.trans (hab.trans ht)
  have e := three_arcs d Γ β W ha hab ht f g h x x
  unfold tiltedSum at e
  simp_rw [←mg_batch d hg] at e
  have q : HasSum (fun k => ∫ p, mg W p ∂batch d Γ β x k) (triM d β a b l m x x).re := by
    apply (hasSum_iff_tendsto_nat_of_nonneg
      (fun _ => integral_nonneg (fun _ => (Real.exp_pos _).le)) _).mpr
    simpa only [Function.comp_def,Complex.re_sum,Complex.ofReal_re,mg] using!
      (Complex.continuous_re.tendsto _).comp e
  have hi : Integrable (mg W) (fromStart d Γ β x) := by
    rw [fromStart,integrable_sum_measure_iff]
    refine ⟨mg_batch_int d hg hb W x,?_⟩
    have z (p : History n) : ‖mg W p‖ = mg W p := Real.norm_of_nonneg (Real.exp_pos _).le
    simp_rw [z]
    exact q.summable
  have t := (hasSum_integral_measure (μ := batch d Γ β x) hi).tendsto_sum_nat
  exact ⟨hi,tendsto_nhds_unique (by simpa only [Function.comp_def,Complex.ofReal_sum,fromStart] using!
    (Complex.continuous_ofReal.tendsto _).comp t) e⟩

-- REPORTS
end SK
end
end
#check SK.mg_batch_int
#print axioms SK.mg_batch_int
#check SK.mg_batch
#print axioms SK.mg_batch
#check SK.count_start
#print axioms SK.count_start
