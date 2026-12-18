module

public import Verified
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.High
variable {p n : ℕ} {r x t : ℝ}
def h (x : ℝ) := -x * Real.log x - (1-x)*Real.log (1-x)
def rate (r : ℝ) := Real.log 2 - h ((1-r)/2)
def c : ℝ := a^2 * Real.tanh 2 / 16
def err (p : ℕ) := Real.exp (-(2*c*p))
def edge (p : ℕ) := Real.sqrt (a^2-2*err p)

theorem component {u : ℝ} (hx : 0 ≤ x) (hu : 0 < u) :
    x * (Real.log u - Real.log x) ≤ u-x := by
  rcases hx.eq_or_lt with hx|hx
  · rw [← hx]; simpa using hu.le
  have h₀ := Real.log_le_sub_one_of_pos (div_pos hu hx)
  rw [Real.log_div hu.ne' hx.ne'] at h₀
  exact (mul_le_mul_of_nonneg_left h₀ hx.le).trans_eq (by rw [mul_sub,mul_div_cancel₀ _ hx.ne',mul_one])

theorem dual (hx : x ∈ Set.Icc (0:ℝ) 1) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    h x + x*Real.log u + (1-x)*Real.log v ≤ Real.log (u+v) := by
  have hp := add_pos hu hv
  have h₁ := component hx.1 (div_pos hu hp)
  have h₂ := component (sub_nonneg.mpr hx.2) (div_pos hv hp)
  rw [Real.log_div hu.ne' hp.ne'] at h₁
  rw [Real.log_div hv.ne' hp.ne'] at h₂
  have he : u/(u+v)+v/(u+v)=1 := by rw [← add_div,div_self hp.ne']
  unfold h
  linarith

theorem split_mem (hr : r ∈ Set.Icc (-1:ℝ) 1) : (1-r)/2 ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by linarith [hr.2],by linarith [hr.1]⟩

theorem quadratic (hr : r ∈ Set.Icc (0:ℝ) 1) : r^2/2 ≤ rate r := by
  have H := dual (split_mem (r:=r) ⟨by linarith [hr.1],hr.2⟩)
    (Real.exp_pos (-r)) (Real.exp_pos r)
  have he : Real.exp (-r)+Real.exp r = 2*Real.cosh r := by rw [Real.cosh_eq]; ring
  rw [Real.log_exp,Real.log_exp,he,Real.log_mul (by norm_num) (Real.cosh_pos _).ne'] at H
  have hc := Real.log_le_log (Real.cosh_pos r) (Real.cosh_le_exp_half_sq r)
  rw [Real.log_exp] at hc
  unfold rate
  linarith

theorem entropy_ceiling (hx : x ∈ Set.Icc (0:ℝ) 1) (s : ℝ) :
    h x - s*x ≤ Real.log (1+Real.exp (-s)) ∧ Real.log (1+Real.exp (-s)) ≤ Real.exp (-s) := by
  have H := dual hx (Real.exp_pos (-s)) zero_lt_one
  rw [Real.log_exp,Real.log_one,add_comm (Real.exp _)] at H
  have he := Real.log_le_sub_one_of_pos (show 0 < 1+Real.exp (-s) by positivity)
  exact ⟨by linarith,by linarith⟩

theorem h_symm (x : ℝ) : h (1-x) = h x := by unfold h; rw [sub_sub_cancel]; ring
theorem rate_abs (r : ℝ) : rate |r| = rate r := by
  rcases le_total 0 r with hr|hr
  · rw [abs_of_nonneg hr]
  · rw [abs_of_nonpos hr,rate,rate,show (1- -r)/2 = 1-(1-r)/2 by ring,h_symm]
end Paper3.High
