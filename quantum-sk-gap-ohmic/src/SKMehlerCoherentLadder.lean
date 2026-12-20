module

public import SKMehlerCoherentGram
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section


noncomputable section
open MeasureTheory

namespace SK.PhysicalRenewal.Mehl

theorem coherent_position_deriv (Ω z x : ℝ) :
    HasDerivAt (coherentTest Ω z) ((-Ω*x+Ω*z)*coherentTest Ω z x) x := by
  have h := ((((hasDerivAt_id x).pow 2).const_mul (-Ω/2)).add
      (((hasDerivAt_id x).mul_const z).const_mul Ω)).sub_const (Ω*z^2/4)
  refine (h.exp.congr_of_eventuallyEq (.of_forall fun _ => ?_)).congr_deriv ?_
  · unfold coherentTest
    congr 1
    simp only [Pi.add_apply,Pi.pow_apply,id_eq]
    ring
  · unfold coherentTest
    simp only [Pi.add_apply,Pi.pow_apply,id_eq]
    rw [show -Ω/2*(x^2) + Ω*(x*z) - Ω*z^2/4 = -Ω*x^2/2+Ω*x*z-Ω*z^2/4 by ring]
    norm_num; ring

theorem coherent_parameter_deriv (Ω z x : ℝ) :
    HasDerivAt (fun w => coherentTest Ω w x)
      ((Ω*x-Ω*z/2)*coherentTest Ω z x) z := by
  have h := (((hasDerivAt_id z).const_mul (Ω*x)).const_add (-Ω*x^2/2)).sub
    (((hasDerivAt_id z).pow 2).const_mul (Ω/4))
  refine (h.exp.congr_of_eventuallyEq (.of_forall fun _ => ?_)).congr_deriv ?_
  · unfold coherentTest
    congr 1
    simp only [Pi.sub_apply,Pi.pow_apply,id_eq]
    ring
  · unfold coherentTest
    simp only [Pi.sub_apply,Pi.pow_apply,id_eq]
    rw [show -Ω*x^2/2 + Ω*x*z - Ω/4*(z^2) = -Ω*x^2/2+Ω*x*z-Ω*z^2/4 by ring]
    norm_num; ring

/-- The true spatial oscillator lowering operation on a generating probe. -/
theorem coherent_lower (Ω z x : ℝ) :
    deriv (coherentTest Ω z) x + Ω*x*coherentTest Ω z x =
      Ω*z*coherentTest Ω z x := by
  rw [(coherent_position_deriv Ω z x).deriv]
  ring

/-- The true spatial raising operation is the doubled parameter derivative. -/
theorem coherent_raise (Ω z x : ℝ) :
    -deriv (coherentTest Ω z) x + Ω*x*coherentTest Ω z x =
      2*deriv (fun w => coherentTest Ω w x) z := by
  rw [(coherent_position_deriv Ω z x).deriv,(coherent_parameter_deriv Ω z x).deriv]
  ring

/-- Exact coordinate displacement, with the non-unit coherent-test
normalization factor retained. -/
theorem coherent_translate (Ω z d x : ℝ) :
    coherentTest Ω z (x-d) =
      Real.exp (-Ω*d^2/4 - Ω*z*d/2) * coherentTest Ω (z+d) x := by
  unfold coherentTest
  rw [←Real.exp_add]
  congr 1
  ring

/-- Driven physical heat propagation on the same generating family, not on
a finite-dimensional cut of the oscillator. -/
theorem drivenKernel_coherent {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t) (f x z : ℝ) :
    (∫ y, drivenKernel Ω t f x y * coherentTest Ω z y) =
      Real.exp (t*f^2/(2*Ω^2) - Ω*t/2 +
        Ω * center Ω f * (1 - Real.exp (-(Ω*t))) * (z-center Ω f)/2) *
      coherentTest Ω (Real.exp (-(Ω*t))*(z-center Ω f)+center Ω f) x := by
  let d := center Ω f
  let A := Real.exp (-(Ω*t))
  let H (y : ℝ) := kernel Ω t (x-d) y * coherentTest Ω z (y+d)
  have hh (y : ℝ) : drivenKernel Ω t f x y * coherentTest Ω z y =
      Real.exp (t*f^2/(2*Ω^2)) * H (y-d) := by
    unfold H drivenKernel
    rw [sub_add_cancel,mul_assoc]
  have htrans (y : ℝ) : coherentTest Ω z (y+d) =
      Real.exp (-Ω*d^2/4 + Ω*z*d/2) * coherentTest Ω (z-d) y := by
    have h := coherent_translate Ω z (-d) y
    convert h using 1 <;> ring
  simp_rw [hh, integral_const_mul]
  rw [integral_sub_right_eq_self (μ:=volume) H d]
  have hH (y : ℝ) : H y = Real.exp (-Ω*d^2/4 + Ω*z*d/2) *
      (kernel Ω t (x-d) y * coherentTest Ω (z-d) y) := by
    unfold H
    rw [htrans,mul_left_comm]
  simp_rw [hH, integral_const_mul]
  rw [kernel_coherentTest hΩ ht, coherent_translate]
  change _ = Real.exp (t*f^2/(2*Ω^2) - Ω*t/2 + Ω * d * (1-A)*(z-d)/2) *
      coherentTest Ω (A*(z-d)+d) x
  simp only [←mul_assoc, ←Real.exp_add]
  congr 2
  unfold A
  ring

#print axioms coherent_lower
#print axioms coherent_raise
#print axioms drivenKernel_coherent

end SK.PhysicalRenewal.Mehl
