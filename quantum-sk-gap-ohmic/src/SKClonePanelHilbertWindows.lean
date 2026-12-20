module
public import SKClonePanelSmoothing
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical
namespace SK

/-- Exact unit-clock rectangular window in the Hilbert space that
    appears in the physical block-overlap law. -/
def cloneWindowFn (A : Set (ℝ×ℝ)) (x : ℝ×ℝ) : ℝ :=
  A.indicator (fun _=>(clock2.real A)⁻¹) x

theorem cloneWindow_mem {A : Set (ℝ×ℝ)} (hA : MeasurableSet A) :
    MemLp (cloneWindowFn A) 2 clock2 :=
  (memLp_const _).indicator hA.nullMeasurableSet

def cloneWindowKern {A : Set (ℝ×ℝ)} (hA : MeasurableSet A) : Kern :=
  (cloneWindow_mem hA).toLp _

def cloneWindowMeasure (A : Set (ℝ×ℝ)) : Measure (ℝ×ℝ) :=
  ENNReal.ofReal ((clock2.real A)⁻¹) • clock2.restrict A

theorem cloneWindowMeasure_probability {A : Set (ℝ×ℝ)} (hA : 0<clock2.real A) :
    IsProbabilityMeasure (cloneWindowMeasure A) := by
  constructor
  unfold cloneWindowMeasure
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
    ← ofReal_measureReal,← ENNReal.ofReal_mul (inv_nonneg.mpr hA.le),
    inv_mul_cancel₀ hA.ne',ENNReal.ofReal_one]

/-- Exact normalized smoothing is precisely a bounded linear
    Hilbert overlap test, on the true SK tape histories. -/
theorem clone_hilbert_window_exact {n : ℕ} (β : ℝ) (p r : History n)
    {A : Set (ℝ×ℝ)} (hA : MeasurableSet A) :
    inner ℝ (cloneWindowKern hA) (Rblock β p r) =
      ∫ x,crossQ β p r x ∂cloneWindowMeasure A := by
  rw [L2.inner_def,cloneWindowMeasure,integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr measureReal_nonneg),smul_eq_mul]
  have he : (∫ x, inner ℝ ((cloneWindowKern hA : Kern) x) (Rblock β p r x) ∂clock2) =
      ∫ x, cloneWindowFn A x * crossQ β p r x ∂clock2 := by
    apply integral_congr_ae
    filter_upwards [(cloneWindow_mem hA).coeFn_toLp,(cross_mem β p r).coeFn_toLp] with x hx hy
    rw [show (cloneWindowKern hA : Kern) x=cloneWindowFn A x from hx,
      show (Rblock β p r : Kern) x=crossQ β p r x from hy]
    rw [Real.inner_apply,mul_comm]
  rw [he]
  unfold cloneWindowFn
  have h (x : ℝ×ℝ) :
      A.indicator (fun _=>(clock2.real A)⁻¹) x * crossQ β p r x =
      A.indicator (fun y=>(clock2.real A)⁻¹ * crossQ β p r y) x := by
    by_cases hx : x∈A <;> simp [hx]
  simp_rw [h]
  rw [integral_indicator hA,integral_const_mul]

end SK
end
end
#print axioms SK.cloneWindowMeasure_probability
#print axioms SK.clone_hilbert_window_exact
