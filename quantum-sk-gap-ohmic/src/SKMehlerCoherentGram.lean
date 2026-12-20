module

public import SKMehlerHermiteGenerating
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section


noncomputable section
open MeasureTheory

namespace SK.PhysicalRenewal.Mehl

private theorem coherent_product (Ω z w x : ℝ) :
    coherentTest Ω z x * coherentTest Ω w x =
      Real.exp (Ω*z*w/2) * Real.exp (-Ω * (x-(z+w)/2)^2) := by
  unfold coherentTest
  rw [←Real.exp_add,←Real.exp_add]
  congr 1
  ring

theorem coherent_product_integrable {Ω : ℝ} (hΩ : 0<Ω) (z w : ℝ) :
    Integrable (fun x => coherentTest Ω z x * coherentTest Ω w x) := by
  simp_rw [coherent_product]
  have hi := (integrable_exp_neg_mul_sq hΩ).comp_sub_right ((z+w)/2)
  exact hi.const_mul _

/-- Exact continuum Gram matrix of all physical coherent probes. Its mixed
coefficient series is that of the original oscillator Fock number basis. -/
theorem coherent_gram (Ω z w : ℝ) :
    (∫ x, coherentTest Ω z x * coherentTest Ω w x) =
      Real.exp (Ω*z*w/2) * Real.sqrt (Real.pi/Ω) := by
  simp_rw [coherent_product,integral_const_mul]
  have h := integral_sub_right_eq_self (μ:=volume)
    (fun x => Real.exp (-Ω*x^2)) ((z+w)/2)
  change (∫ x, Real.exp (-Ω*(x-(z+w)/2)^2)) = (∫ x, Real.exp (-Ω*x^2)) at h
  rw [h,integral_gaussian]

/-- These are actual square-integrable continuum states. -/
theorem coherent_memLp {Ω : ℝ} (hΩ : 0<Ω) (z : ℝ) :
    MemLp (coherentTest Ω z) 2 volume := by
  have hc : Continuous (coherentTest Ω z) := by unfold coherentTest; fun_prop
  exact (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr (by
    simpa [pow_two] using coherent_product_integrable hΩ z z)

#print axioms coherent_gram
#print axioms coherent_memLp

end SK.PhysicalRenewal.Mehl
