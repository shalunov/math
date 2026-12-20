module
public import SKClockSquare

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}

def leg (β : ℝ) (p : History n) (e : Bond n) (u : ℝ) :=
  fieldCoeff β (spinPath p (β*u)) e

def clockCoeff (β : ℝ) (p : History n) (e : Bond n) := ∫ u, leg β p e u ∂clock

def Gaction (β : ℝ) (g : Sample n) (p : History n) := linear (clockCoeff β p) g

theorem leg_int (β : ℝ) (p : History n) (e : Bond n) : Integrable (leg β p e) clock := by
  have a := (measurable_of_finite (fun x : Cube n => fieldCoeff β x e)).comp (time_path p β)
  refine Integrable.of_bound a.aestronglyMeasurable |β / Real.sqrt (2*n)| ?_
  filter_upwards with t
  simp only [leg,fieldCoeff,bond,Real.norm_eq_abs,abs_mul]
  change _ * (|spin p e.1 (β*t)| * |spin p e.2 (β*t)|) ≤ _
  rw [abs_spin,abs_spin,mul_one,mul_one]

theorem action_coeff (β : ℝ) (p : History n) (e : Bond n) :
    clockCoeff β p e = β / Real.sqrt (2*n) *
      ∫ u, spin p e.1 (β*u) * spin p e.2 (β*u) ∂clock := by
  unfold clockCoeff leg fieldCoeff
  rw [integral_const_mul];rfl

theorem action_integral (β : ℝ) (g : Sample n) (p : History n) :
    Gaction β g p = ∫ u, -β * energy g (spinPath p (β*u)) ∂clock := by
  simp_rw [exponent,linear]
  erw [integral_finsetSum _ fun i _ => (leg_int β p i).mul_const (g i)]
  simp_rw [integral_mul_const];rfl

theorem action_clock (hb : 0 < β) (g : Sample n) (p : History n) :
    Gaction β g p = -(∫ t in (0:ℝ)..β, energy g (spinPath p t)) := by
  rw [action_integral,integral_const_mul,clock,← intervalIntegral.integral_of_le zero_le_one]
  have a := intervalIntegral.integral_comp_mul_left (a := (0:ℝ)) (b := 1)
    (fun t => energy g (spinPath p t)) hb.ne'
  rw [a,mul_zero,mul_one,smul_eq_mul,← mul_assoc,neg_mul,mul_inv_cancel₀ hb.ne',neg_one_mul]

theorem clockCoeff_product (hn : 0 < n) (β : ℝ) (p r : History n) :
    (∑ e, clockCoeff β p e * clockCoeff β r e) = n * (β^2 / 2) * ‖Rblock β p r‖^2 := by
  rw [cross_norm,← integral_const_mul]
  have a (y : ℝ × ℝ) : (n:ℝ) * (β^2 / 2) * crossQ β p r y ^ 2 =
      ∑ e, leg β p e y.1 * leg β r e y.2 := (contraction hn _ _ _).symm
  simp_rw [a]
  erw [integral_finsetSum _ (fun e _ => (leg_int β p e).mul_prod (leg_int β r e))]
  exact Finset.sum_congr rfl fun e _ => (integral_prod_mul (leg β p e) (leg β r e)).symm

theorem action_covariance (hn : 0 < n) (β : ℝ) (p r : History n) :
    (∫ g, Gaction β g p * Gaction β g r ∂disorder n) = n * (β^2 / 2) * ‖Rblock β p r‖^2 :=
  (linear_cov _ _).trans (clockCoeff_product hn β p r)

theorem action_laplace (hn : 0 < n) (β u : ℝ) (p : History n) :
    (∫ g, Real.exp (u * Gaction β g p) ∂disorder n) =
      Real.exp (n * (u^2 * β^2 / 4) * ‖Qblock β p‖^2) := by
  have e (g : Sample n) : u * Gaction β g p = linear (fun i => u * clockCoeff β p i) g := by
    simp only [Gaction,linear,Finset.mul_sum,mul_assoc]
  simp_rw [e]
  rw [laplace]
  simp_rw [mul_pow,← Finset.mul_sum]
  have a := clockCoeff_product hn β p p
  simp_rw [← sq] at a
  rw [a,Qblock];ring_nf

-- REPORTS
end SK
end
end
#check SK.leg_int
#print axioms SK.leg_int
#check SK.action_coeff
#print axioms SK.action_coeff
#check SK.action_integral
#print axioms SK.action_integral
#check SK.action_clock
#print axioms SK.action_clock
#check SK.clockCoeff_product
#print axioms SK.clockCoeff_product
#check SK.action_covariance
#print axioms SK.action_covariance
#check SK.action_laplace
#print axioms SK.action_laplace
