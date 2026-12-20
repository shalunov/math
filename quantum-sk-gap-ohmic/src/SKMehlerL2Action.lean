module

public import SKMehlerSemigroup
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section


noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal

namespace SK.PhysicalRenewal.Mehl

def heatAction (Ω t : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, kernel Ω t x y * f y

private theorem kernel_pair_continuous (Ω t : ℝ) :
    Continuous (fun q : ℝ × ℝ => kernel Ω t q.1 q.2) := by
  unfold kernel exponent
  fun_prop

private theorem kernel_row_continuous (Ω t x : ℝ) :
    Continuous (kernel Ω t x) := by
  unfold kernel exponent
  fun_prop

/-- Every row of the true continuum propagator has an exact finite square
norm, found by symmetry and the exact scalar semigroup composition. -/
theorem kernel_sq_row {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t) (x : ℝ) :
    (∫ y, (kernel Ω t x y)^2) = kernel Ω (t+t) x x := by
  convert kernel_convolution hΩ ht ht x x using 1
  congr 1
  funext y
  rw [pow_two,kernel_symm Ω t y x]

theorem kernel_row_memLp {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t) (x : ℝ) :
    MemLp (kernel Ω t x) 2 volume := by
  apply (memLp_two_iff_integrable_sq (kernel_row_continuous Ω t x).aestronglyMeasurable).mpr
  apply Integrable.of_integral_ne_zero
  rw [kernel_sq_row hΩ ht]
  exact (kernel_pos hΩ (add_pos ht ht) x x).ne'

/-- No convention about Bochner integrals of nonintegrable functions is used
for the scalar action: every spatial row acts absolutely on an L² state. -/
theorem kernel_act_integrable {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t) {f : ℝ → ℝ}
    (hf : MemLp f 2 volume) (x : ℝ) :
    Integrable (fun y => kernel Ω t x y * f y) :=
  (kernel_row_memLp hΩ ht x).integrable_mul hf

private theorem action_aestronglyMeasurable (Ω t : ℝ) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f volume) : AEStronglyMeasurable (heatAction Ω t f) volume := by
  have hi : AEStronglyMeasurable (fun q : ℝ × ℝ => kernel Ω t q.1 q.2 * f q.2)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    (kernel_pair_continuous Ω t).aestronglyMeasurable.mul hf.comp_snd
  exact hi.integral_prod_right'

theorem kernel_act_pointwise_sq {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t) {f : ℝ → ℝ}
    (hf : MemLp f 2 volume) (x : ℝ) :
    (heatAction Ω t f x)^2 ≤ kernel Ω (t+t) x x * (∫ y, (f y)^2) := by
  have h2 : (2:ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have hE : ENNReal.ofReal (2:ℝ) = 2 := by norm_num
  have hk : MemLp (kernel Ω t x) (ENNReal.ofReal 2) volume :=
    hE.symm ▸ kernel_row_memLp hΩ ht x
  have hl : MemLp f (ENNReal.ofReal 2) volume := hE.symm ▸ hf
  have hH := integral_mul_norm_le_Lp_mul_Lq h2 hk hl
  simp only [Real.rpow_two,Real.norm_eq_abs,sq_abs, ←Real.sqrt_eq_rpow] at hH
  rw [kernel_sq_row hΩ ht] at hH
  have hS : |heatAction Ω t f x| ≤
      Real.sqrt (kernel Ω (t+t) x x) * Real.sqrt (∫ y, (f y)^2) := by
    refine (show |heatAction Ω t f x| ≤ ∫ y, |kernel Ω t x y| * |f y| from ?_).trans hH
    unfold heatAction
    simpa only [Real.norm_eq_abs,abs_mul] using
      (norm_integral_le_integral_norm (f:=fun y => kernel Ω t x y * f y))
  have hP : 0 ≤ Real.sqrt (kernel Ω (t+t) x x) * Real.sqrt (∫ y, (f y)^2) := by positivity
  have hsq := mul_nonneg (sub_nonneg.mpr hS) (add_nonneg (abs_nonneg (heatAction Ω t f x)) hP)
  have hh : |heatAction Ω t f x|^2 ≤
      (Real.sqrt (kernel Ω (t+t) x x) * Real.sqrt (∫ y, (f y)^2))^2 := by
    nlinarith only [hsq]
  rw [sq_abs,mul_pow,Real.sq_sqrt (kernel_pos hΩ (add_pos ht ht) x x).le,
    Real.sq_sqrt (integral_nonneg (fun y => sq_nonneg (f y)))] at hh
  exact hh

/-- At each positive time the physical Lebesgue heat integral maps all L²
states to L², with the exact finite Hilbert–Schmidt square-norm bound. -/
theorem kernel_act_l2 {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t) {f : ℝ → ℝ}
    (hf : MemLp f 2 volume) :
    MemLp (heatAction Ω t f) 2 volume ∧
      (∫ x, heatAction Ω t f x ^ 2) ≤ (2*Real.sinh (Ω*(t+t)/2))⁻¹ * (∫ y, f y ^ 2) := by
  have hm := action_aestronglyMeasurable Ω t hf.aestronglyMeasurable
  have hd := (kernel_diag_integrable hΩ (add_pos ht ht)).mul_const (∫ y, f y^2)
  have hsq := kernel_act_pointwise_sq hΩ ht hf
  have hi : Integrable (fun x => heatAction Ω t f x ^ 2) := by
    apply hd.mono' (hm.pow 2)
    exact ae_of_all _ fun x => by
      change ‖heatAction Ω t f x ^ 2‖ ≤ _
      rw [Real.norm_of_nonneg (sq_nonneg (heatAction Ω t f x))]
      exact hsq x
  refine ⟨(memLp_two_iff_integrable_sq hm).mpr hi, ?_⟩
  have hh := integral_mono hi hd hsq
  rw [integral_mul_const,kernel_trace hΩ (add_pos ht ht)] at hh
  exact hh

#print axioms kernel_sq_row
#print axioms kernel_act_integrable
#print axioms kernel_act_l2

end SK.PhysicalRenewal.Mehl
