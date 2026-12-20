module

public import SKMehlerScalar

@[expose] public section


noncomputable section
open MeasureTheory

namespace SK.PhysicalRenewal.Mehl

/-- A one-variable Hermite generating probe; changing its parameter probes all
number states without truncating the original continuum oscillator. -/
def coherentTest (Ω z x : ℝ) : ℝ :=
  Real.exp (-Ω*x^2/2 + Ω*x*z - Ω*z^2/4)

private def damp (Ω t : ℝ) : ℝ := Real.exp (-(Ω*t))
private def quad (Ω t : ℝ) : ℝ := Ω * Real.exp (Ω*t) / (2 * Real.sinh (Ω*t))

private theorem exp_comp (u : ℝ) :
    Real.exp u * Real.exp (-u) = 1 := by rw [←Real.exp_add, add_neg_cancel, Real.exp_zero]

private theorem sinh_comp (u : ℝ) :
    2 * Real.sinh u * Real.exp (-u) = 1 - Real.exp (-u)^2 := by
  rw [Real.sinh_eq]
  nlinarith only [exp_comp u]

private theorem quad_pos {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t) :
    0<quad Ω t := by
  have hs : 0<Real.sinh (Ω*t) := Real.sinh_pos_iff.mpr (mul_pos hΩ ht)
  unfold quad
  positivity

private theorem quad_comp {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t) :
    quad Ω t * (1 - damp Ω t^2) = Ω := by
  have hs := Real.sinh_pos_iff.mpr (mul_pos hΩ ht)
  unfold damp
  rw [←sinh_comp]
  unfold quad
  calc
    _ = Ω * (Real.exp (Ω*t) * Real.exp (-(Ω*t))) := by
      field_simp [hs.ne']
    _ = Ω := by rw [exp_comp,mul_one]

private theorem exp_ground {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t) (x y : ℝ) :
    exponent Ω t x y - Ω*y^2/2 =
      -Ω*x^2/2 - quad Ω t*(y-damp Ω t*x)^2 := by
  have hs := Real.sinh_pos_iff.mpr (mul_pos hΩ ht)
  have hp := exp_comp (Ω*t)
  have hcm : Real.cosh (Ω*t) - Real.sinh (Ω*t) = damp Ω t := by
    exact Real.cosh_sub_sinh (Ω*t)
  have hcp : Real.cosh (Ω*t) + Real.sinh (Ω*t) = Real.exp (Ω*t) := by
    exact Real.cosh_add_sinh (Ω*t)
  have hq : Real.exp (Ω*t) * damp Ω t = 1 := hp
  have hq2 : Real.exp (Ω*t) * damp Ω t^2 = damp Ω t := by
    rw [pow_two, ←mul_assoc, hq, one_mul]
  have he : Real.cosh (Ω*t) = damp Ω t + Real.sinh (Ω*t) := by linarith
  unfold exponent quad
  field_simp [hs.ne']
  rw [he]
  have hq3 : damp Ω t + 2 * Real.sinh (Ω*t) = Real.exp (Ω*t) := by linarith
  linear_combination -2*x*y * hq + x^2*hq2 - y^2*hq3

private theorem exponent_coherent {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t) (x y z : ℝ) :
    exponent Ω t x y + (-Ω*y^2/2 + Ω*y*z - Ω*z^2/4) =
      (-Ω*x^2/2 + Ω*x*(damp Ω t*z) - Ω*(damp Ω t*z)^2/4) -
        quad Ω t*(y-(damp Ω t*x + (1-damp Ω t^2)*z/2))^2 := by
  rw [show exponent Ω t x y + (-Ω*y^2/2 + Ω*y*z - Ω*z^2/4) =
      (exponent Ω t x y - Ω*y^2/2) + Ω*y*z - Ω*z^2/4 by ring, exp_ground hΩ ht]
  linear_combination
    (-y*z + damp Ω t*x*z + (1-damp Ω t^2)*z^2/4) * quad_comp hΩ ht

private theorem norm_coherent {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t) :
    normalizer Ω t*Real.sqrt (Real.pi / quad Ω t) = Real.exp (-(Ω*t)/2) := by
  have hs := Real.sinh_pos_iff.mpr (mul_pos hΩ ht)
  have hE : 0<Real.exp (Ω*t) := Real.exp_pos _
  unfold normalizer
  rw [←Real.sqrt_mul (by positivity)]
  have h : Ω/(2*Real.pi*Real.sinh (Ω*t))*(Real.pi/quad Ω t) =
      Real.exp (-(Ω*t)) := by
    unfold quad
    rw [Real.exp_neg]
    field_simp [hΩ.ne',hs.ne',Real.pi_ne_zero,hE.ne']
  rw [h, show Real.exp (-(Ω*t)) = Real.exp (-(Ω*t)/2)^2 by
    rw [pow_two,←Real.exp_add]; congr 1; ring, Real.sqrt_sq_eq_abs]
  exact abs_of_pos (Real.exp_pos _)

/-- Exact physical continuum kernel on the full coherent generating family.
The amplitude explicitly retains zero-point energy. -/
theorem kernel_coherentTest {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t) (x z : ℝ) :
    (∫ y, kernel Ω t x y * coherentTest Ω z y) =
      Real.exp (-(Ω*t)/2) * coherentTest Ω (Real.exp (-(Ω*t))*z) x := by
  let m := damp Ω t*x + (1-damp Ω t^2)*z/2
  have hpt (y : ℝ) : kernel Ω t x y * coherentTest Ω z y =
      (normalizer Ω t * coherentTest Ω (damp Ω t*z) x) *
        Real.exp (-quad Ω t*(y-m)^2) := by
    unfold coherentTest kernel m
    rw [mul_assoc, ←Real.exp_add, exponent_coherent hΩ ht, sub_eq_add_neg,
      Real.exp_add]
    simp only [neg_mul, mul_assoc]
  simp_rw [hpt, integral_const_mul]
  have he := integral_sub_right_eq_self (μ:=volume)
    (fun y : ℝ => Real.exp (-quad Ω t*y^2)) m
  change (∫ y : ℝ, Real.exp (-quad Ω t*(y-m)^2)) =
    (∫ y : ℝ, Real.exp (-quad Ω t*y^2)) at he
  rw [he, integral_gaussian, mul_right_comm, norm_coherent hΩ ht]
  rfl

/-- The exact unnormalized continuum oscillator ground wavefunction has
physical energy Ω/2 under the same kernel. -/
theorem kernel_ground_wave {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t) (x : ℝ) :
    (∫ y, kernel Ω t x y * Real.exp (-Ω*y^2/2)) =
      Real.exp (-(Ω*t)/2) * Real.exp (-Ω*x^2/2) := by
  simpa [coherentTest] using kernel_coherentTest hΩ ht x 0

#print axioms kernel_coherentTest
#print axioms kernel_ground_wave

end SK.PhysicalRenewal.Mehl
