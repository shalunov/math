module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section


noncomputable section
open Function MeasureTheory

namespace SK.PhysicalRenewal.Mehl

variable {J : Type*} [Fintype J]

omit [Fintype J] in
/-- Exact scalar square completion for an arbitrary symmetric physical
endpoint precision form. No diagonalization or finite difference estimate
is used. The required endpoint source is its actual precision row at z. -/
theorem gaussian_endpoint_complete_square
    (A : (J→ℝ) →ₗ[ℝ] (J→ℝ) →ₗ[ℝ] ℝ)
    (hsym : ∀ x y,A x y=A y x) (x z : J→ℝ) :
    -(A x x)/2 + A z x = (A z z)/2 - (A (x-z) (x-z))/2 := by
  simp only [map_sub,LinearMap.sub_apply,hsym x z]
  ring

/-- Actual Lebesgue tilt/translation on the periodic calendar endpoints.
The test can be a signed force observable. Positive-definite domination is
proved independently for the original Mehler precision. -/
theorem gaussian_endpoint_tilt_translate
    (A : (J→ℝ) →ₗ[ℝ] (J→ℝ) →ₗ[ℝ] ℝ)
    (hsym : ∀ x y,A x y=A y x) (z : J→ℝ) (F : (J→ℝ)→ℝ) :
    (∫ x, F x * Real.exp (-(A x x)/2+A z x)) =
      Real.exp ((A z z)/2) * ∫ x, F (x+z)*Real.exp (-(A x x)/2) := by
  let G (x : J→ℝ) := F (x+z)*Real.exp (-(A x x)/2)
  have he (x : J→ℝ) : F x * Real.exp (-(A x x)/2+A z x) =
      Real.exp ((A z z)/2)*G (x-z) := by
    rw [gaussian_endpoint_complete_square A hsym,sub_eq_add_neg,Real.exp_add]
    simp only [G,sub_add_cancel,neg_div]
    ring
  simp_rw [he]
  rw [integral_const_mul]
  exact congrArg (fun u : ℝ => Real.exp ((A z z)/2)*u)
    (integral_sub_right_eq_self (μ:=volume) G z)

#print axioms gaussian_endpoint_tilt_translate
end SK.PhysicalRenewal.Mehl
