module

public import SKMehlerScalar
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace SK.PhysicalRenewal.Mehl

def cA (Ω t : ℝ) := Ω*Real.cosh (Ω*t)/(2*Real.sinh (Ω*t))
def cB (Ω t : ℝ) := Ω/Real.sinh (Ω*t)
def cRad (Ω t : ℝ) := Ω/(2*Real.pi*Real.sinh (Ω*t))
def xSlope (Ω t x y : ℝ) := -2*cA Ω t*x+cB Ω t*y

theorem exponent_alt (Ω t x y : ℝ) :
    exponent Ω t x y = -cA Ω t*(x^2+y^2)+cB Ω t*x*y := by
  simp only [exponent,cA,cB,div_eq_mul_inv,mul_inv_rev]
  ring

theorem kernel_alt (Ω t x y : ℝ) :
    kernel Ω t x y =
      normalizer Ω t*Real.exp (-cA Ω t*(x^2+y^2)+cB Ω t*x*y) := by
  rw [kernel,exponent_alt]

private theorem deriv_scaled (Ω t : ℝ) :
    HasDerivAt (fun u : ℝ => Ω*u) Ω t := by
  simpa using (hasDerivAt_id t).const_mul Ω

private theorem deriv_scaled_sinh (Ω t : ℝ) :
    HasDerivAt (fun u : ℝ => Real.sinh (Ω*u)) (Real.cosh (Ω*t)*Ω) t :=
  (Real.hasDerivAt_sinh (Ω*t)).comp t (deriv_scaled Ω t)

private theorem deriv_scaled_cosh (Ω t : ℝ) :
    HasDerivAt (fun u : ℝ => Real.cosh (Ω*u)) (Real.sinh (Ω*t)*Ω) t :=
  (Real.hasDerivAt_cosh (Ω*t)).comp t (deriv_scaled Ω t)

theorem hasDerivAt_cA {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t) :
    HasDerivAt (cA Ω) (-(Ω^2)/(2*Real.sinh (Ω*t)^2)) t := by
  have hs := Real.sinh_pos_iff.mpr (mul_pos hΩ ht)
  have h := ((deriv_scaled_cosh Ω t).const_mul Ω).div
    ((deriv_scaled_sinh Ω t).const_mul 2) (by positivity)
  refine h.congr_deriv ?_
  have hi := Real.cosh_sq_sub_sinh_sq (Ω*t)
  have ha : Real.cosh (Ω*t)^2 = Real.sinh (Ω*t)^2+1 := by linarith only [hi]
  field_simp [hs.ne']
  ring_nf
  rw [ha]
  ring

theorem hasDerivAt_cB {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t) :
    HasDerivAt (cB Ω) (-(Ω^2)*Real.cosh (Ω*t)/Real.sinh (Ω*t)^2) t := by
  have hs := Real.sinh_pos_iff.mpr (mul_pos hΩ ht)
  have h := (hasDerivAt_const t Ω).div (deriv_scaled_sinh Ω t) hs.ne'
  refine h.congr_deriv ?_
  ring

private theorem hasDerivAt_cRad {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t) :
    HasDerivAt (cRad Ω) (-2*cA Ω t*cRad Ω t) t := by
  have hs := Real.sinh_pos_iff.mpr (mul_pos hΩ ht)
  have h := (hasDerivAt_const t Ω).div
    ((deriv_scaled_sinh Ω t).const_mul (2*Real.pi)) (by positivity)
  refine h.congr_deriv ?_
  unfold cA cRad
  field_simp [hs.ne',Real.pi_ne_zero]
  ring

theorem hasDerivAt_normalizer {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t) :
    HasDerivAt (normalizer Ω) (-cA Ω t*normalizer Ω t) t := by
  have hs := Real.sinh_pos_iff.mpr (mul_pos hΩ ht)
  have hr : 0<cRad Ω t := by unfold cRad; positivity
  have h := (hasDerivAt_cRad hΩ ht).sqrt hr.ne'
  have hx : 0<Real.sqrt (cRad Ω t) := Real.sqrt_pos.mpr hr
  have hi := Real.sq_sqrt hr.le
  refine h.congr_deriv ?_
  change (-2*cA Ω t*cRad Ω t) / (2*Real.sqrt (cRad Ω t)) =
    -cA Ω t * Real.sqrt (cRad Ω t)
  apply (div_eq_iff (by positivity : (2*Real.sqrt (cRad Ω t))≠0)).mpr
  linear_combination (2*cA Ω t) * hi

theorem hasDerivAt_xSlope (Ω t x y : ℝ) :
    HasDerivAt (fun u => xSlope Ω t u y) (-2*cA Ω t) x := by
  simpa [xSlope] using ((hasDerivAt_id x).const_mul (-2*cA Ω t)).add_const (cB Ω t*y)

theorem hasDerivAt_kernel_x (Ω t x y : ℝ) :
    HasDerivAt (fun u => kernel Ω t u y) (xSlope Ω t x y*kernel Ω t x y) x := by
  have h := ((((hasDerivAt_id x).pow 2).add_const (y^2)).const_mul (-cA Ω t)).add
    (((hasDerivAt_id x).const_mul (cB Ω t)).mul_const y)
  have he := h.exp.const_mul (normalizer Ω t)
  simp_rw [kernel_alt]
  refine he.congr_deriv ?_
  unfold xSlope
  norm_num [id]
  ring

theorem deriv_kernel_xx (Ω t x y : ℝ) :
    deriv (fun u => deriv (fun v => kernel Ω t v y) u) x =
      (xSlope Ω t x y^2-2*cA Ω t)*kernel Ω t x y := by
  simp_rw [(hasDerivAt_kernel_x Ω t _ y).deriv]
  have h := ((hasDerivAt_xSlope Ω t x y).mul (hasDerivAt_kernel_x Ω t x y)).deriv
  change deriv ((fun u => xSlope Ω t u y) * fun u => kernel Ω t u y) x = _
  rw [h]
  ring

def tSlope (Ω t x y : ℝ) :=
  -cA Ω t + Ω^2/(2*Real.sinh (Ω*t)^2)*(x^2+y^2) -
    Ω^2*Real.cosh (Ω*t)/Real.sinh (Ω*t)^2*x*y

theorem hasDerivAt_kernel_time {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t) (x y : ℝ) :
    HasDerivAt (fun u => kernel Ω u x y) (tSlope Ω t x y*kernel Ω t x y) t := by
  have he := (((hasDerivAt_cA hΩ ht).neg.mul_const (x^2+y^2)).add
    (((hasDerivAt_cB hΩ ht).mul_const x).mul_const y)).exp
  have h := (hasDerivAt_normalizer hΩ ht).mul he
  simp_rw [kernel_alt]
  refine h.congr_deriv ?_
  unfold tSlope
  simp only [Pi.add_apply,Pi.neg_apply]
  ring

theorem slope_generator_identity {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t) (x y : ℝ) :
    tSlope Ω t x y = (xSlope Ω t x y^2-2*cA Ω t)/2-Ω^2*x^2/2 := by
  have hs := Real.sinh_pos_iff.mpr (mul_pos hΩ ht)
  have hi := Real.cosh_sq_sub_sinh_sq (Ω*t)
  unfold tSlope xSlope cA cB
  field_simp [hs.ne']
  have ha : Real.cosh (Ω*t)^2 = Real.sinh (Ω*t)^2+1 := by linarith only [hi]
  ring_nf
  rw [ha]
  ring

/-- The explicit physical scalar propagator solves the actual harmonic
oscillator heat equation, not a discretized or commuting surrogate. -/
theorem kernel_harmonic_heat_equation {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t) (x y : ℝ) :
    deriv (fun u => kernel Ω u x y) t =
      (deriv (fun u => deriv (fun v => kernel Ω t v y) u) x)/2
        - (Ω^2*x^2/2)*kernel Ω t x y := by
  rw [(hasDerivAt_kernel_time hΩ ht x y).deriv, deriv_kernel_xx,
    slope_generator_identity hΩ ht]
  ring

#print axioms kernel_harmonic_heat_equation

end SK.PhysicalRenewal.Mehl
