import ADLocal

/-! A one-sided maximal estimate for the errors of a fixed local code,
without independence, mixing, or a uniform modulus for the conjugacy. -/
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift

variable {X : Type} (S : X → X) (F : Set X) (a : ℝ)

def peak : ℕ → X → ℝ
  | 0, _ => 0
  | n+1, x => max 0 (F.indicator (fun _ => (1:ℝ)) x - a + peak n (S x))

def excess (n : ℕ) := {x | 0 < peak S F a n x}

theorem peak_nonneg (n : ℕ) (x : X) : 0 ≤ peak S F a n x := by
  cases n
  · exact le_rfl
  · exact le_max_left _ _

theorem peak_mono (x : X) : Monotone (fun n => peak S F a n x) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing x with
  | zero => exact peak_nonneg S F a _ x
  | succ n ih =>
    simp only [peak]
    exact max_le_max le_rfl (add_le_add_right (ih (S x)) _)

theorem excess_mono : Monotone (excess S F a) :=
  fun _ _ h _ hx => lt_of_lt_of_le hx (peak_mono S F a _ h)

theorem step_ineq (n : ℕ) (x : X) :
    peak S F a n x + (excess S F a n).indicator (fun _ => a) x ≤
    F.indicator (fun _ => (1:ℝ)) x + peak S F a n (S x) := by
  by_cases hx : x ∈ excess S F a n
  · rw [indicator_of_mem hx]
    change 0 < peak S F a n x at hx
    cases n with
    | zero => exact (lt_irrefl _ hx).elim
    | succ n =>
      have he := peak_mono S F a (S x) (Nat.le_succ n)
      change peak S F a n (S x) ≤ peak S F a (n+1) (S x) at he
      rw [peak] at hx ⊢
      rw [max_eq_right (lt_of_not_ge fun h => (not_le_of_gt hx)
        (max_le le_rfl h)).le]
      linarith
  · rw [indicator_of_notMem hx,add_zero]
    exact (not_lt.mp hx).trans (add_nonneg
      (indicator_nonneg (fun _ _ => zero_le_one) _) (peak_nonneg S F a _ _))

variable [MeasurableSpace X] {S F} {μ : Measure X} [IsFiniteMeasure μ]

theorem peak_measurable (hS : Measurable S) (hF : MeasurableSet F) (n : ℕ) :
    Measurable (peak S F a n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact measurable_const.max
      (((measurable_const.indicator hF).sub measurable_const).add (ih.comp hS))

theorem peak_integrable (hS : MeasurePreserving S μ μ) (hF : MeasurableSet F) (n : ℕ) :
    Integrable (peak S F a n) μ := by
  induction n with
  | zero => exact integrable_const _
  | succ n ih =>
    exact (integrable_const (0:ℝ)).sup
      ((((integrable_const (1:ℝ)).indicator hF).sub (integrable_const a)).add
        (hS.integrable_comp_of_integrable ih))

theorem finite_max (hS : MeasurePreserving S μ μ) (hF : MeasurableSet F) (n : ℕ) :
    μ.real (excess S F a n) * a ≤ μ.real F := by
  have hm := peak_measurable a hS.measurable hF n
  have he : MeasurableSet (excess S F a n) :=
    measurableSet_lt measurable_const hm
  have hi := peak_integrable a hS hF n
  have hj := hS.integrable_comp_of_integrable hi
  have hk := ((integrable_const (μ:=μ) a).indicator he)
  have hl := (integrable_const (μ:=μ) (1:ℝ)).indicator hF
  have hb := integral_mono (hi.add hk) (hl.add hj) (step_ineq S F a n)
  have hv : (∫ x, peak S F a n (S x) ∂μ) = ∫ x, peak S F a n x ∂μ := by
    have h := integral_map (μ:=μ) hS.measurable.aemeasurable
      (f:=peak S F a n) hm.aestronglyMeasurable
    rwa [hS.map_eq,eq_comm] at h
  simp only [Pi.add_apply] at hb
  rw [integral_add hi hk,integral_add hl hj,integral_indicator_const _ he,
    integral_indicator_const _ hF,smul_eq_mul,smul_eq_mul,mul_one] at hb
  simp only [Function.comp_apply,hv] at hb
  linarith

end ToralAbC.Nested.Descent.Shift
