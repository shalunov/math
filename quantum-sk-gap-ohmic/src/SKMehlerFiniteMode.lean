module

public import SKMehlerSpatialTrace
public import SKMehlerTraceCalendar
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section


noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal

namespace SK.PhysicalRenewal.Mehl

variable {J : Type*} [Fintype J]

def finiteKernel (Ω : J → ℝ) (t : ℝ) (x y : J → ℝ) : ℝ :=
  ∏ j, kernel (Ω j) t (x j) (y j)

def finiteDrivenKernel (Ω f : J → ℝ) (t : ℝ) (x y : J → ℝ) : ℝ :=
  ∏ j, drivenKernel (Ω j) t (f j) (x j) (y j)

theorem finiteKernel_pair_continuous (Ω : J → ℝ) (t : ℝ) :
    Continuous (fun q : (J→ℝ) × (J→ℝ) => finiteKernel Ω t q.1 q.2) := by
  unfold finiteKernel
  apply continuous_finsetProd
  intro j _
  unfold kernel exponent
  fun_prop

theorem finiteKernel_pos {Ω : J → ℝ} {t : ℝ} (hΩ : ∀ j, 0<Ω j) (ht : 0<t)
    (x y : J → ℝ) : 0 < finiteKernel Ω t x y :=
  Finset.prod_pos fun j _ => kernel_pos (hΩ j) ht (x j) (y j)

/-- Actual multi-mode physical Gaussian propagation composes in Lebesgue
coordinates, with no growth-dependent cutoff on any oscillator mode. -/
theorem finiteKernel_convolution {Ω : J → ℝ} {s t : ℝ}
    (hΩ : ∀ j, 0<Ω j) (hs : 0<s) (ht : 0<t) (x y : J → ℝ) :
    (∫ z, finiteKernel Ω s x z * finiteKernel Ω t z y) = finiteKernel Ω (s+t) x y := by
  unfold finiteKernel
  simp_rw [←Finset.prod_mul_distrib]
  rw [integral_fintype_prod_volume_eq_prod (fun (j : J) (z : ℝ) => kernel (Ω j) s (x j) z * kernel (Ω j) t z (y j))]
  simp_rw [kernel_convolution (hΩ _) hs ht]

theorem finiteKernel_row_sq {Ω : J → ℝ} {t : ℝ} (hΩ : ∀ j, 0<Ω j) (ht : 0<t)
    (x : J → ℝ) : (∫ y, finiteKernel Ω t x y ^ 2) = finiteKernel Ω (t+t) x x := by
  unfold finiteKernel
  simp_rw [pow_two,←Finset.prod_mul_distrib]
  rw [integral_fintype_prod_volume_eq_prod (fun (j : J) (y : ℝ) => kernel (Ω j) t (x j) y * kernel (Ω j) t (x j) y)]
  simp_rw [←pow_two,kernel_sq_row (hΩ _) ht]

set_option maxHeartbeats 450000 in
theorem finiteKernel_row_memLp {Ω : J → ℝ} {t : ℝ} (hΩ : ∀ j, 0<Ω j) (ht : 0<t)
    (x : J → ℝ) : MemLp (finiteKernel Ω t x) 2 volume := by
  have hc : Continuous (finiteKernel Ω t x) := by
    unfold finiteKernel
    apply continuous_finsetProd
    intro j _
    unfold kernel exponent
    fun_prop
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
  apply Integrable.of_integral_ne_zero
  rw [finiteKernel_row_sq hΩ ht]
  exact (finiteKernel_pos hΩ (add_pos ht ht) x x).ne'

theorem finiteKernel_diagonal_int {Ω : J → ℝ} {t : ℝ} (hΩ : ∀ j, 0<Ω j) (ht : 0<t) :
    (∫ x, finiteKernel Ω t x x) = ∏ j, (2*Real.sinh (Ω j*t/2))⁻¹ := by
  unfold finiteKernel
  rw [integral_fintype_prod_volume_eq_prod (fun (j : J) (x : ℝ) => kernel (Ω j) t x x)]
  simp_rw [kernel_trace (hΩ _) ht]

theorem finiteKernel_diag_integrable {Ω : J → ℝ} {t : ℝ}
    (hΩ : ∀ j, 0<Ω j) (ht : 0<t) : Integrable (fun x => finiteKernel Ω t x x) := by
  apply Integrable.of_integral_ne_zero
  rw [finiteKernel_diagonal_int hΩ ht]
  exact (Finset.prod_pos fun j _ => inv_pos.mpr (mul_pos two_pos
    (Real.sinh_pos_iff.mpr (div_pos (mul_pos (hΩ j) ht) two_pos)))).ne'

/-- Exact diagonal weight of the actual finite-mode linearly driven bath. -/
theorem finiteDrivenKernel_trace {Ω f : J → ℝ} {t : ℝ}
    (hΩ : ∀ j, 0<Ω j) (ht : 0<t) :
    (∫ x, finiteDrivenKernel Ω f t x x) =
      ∏ j, Real.exp (t*(f j)^2/(2*(Ω j)^2)) * (2*Real.sinh (Ω j*t/2))⁻¹ := by
  unfold finiteDrivenKernel
  rw [integral_fintype_prod_volume_eq_prod (fun (j : J) (x : ℝ) => drivenKernel (Ω j) t (f j) x x)]
  simp_rw [driven_diag_trace (hΩ _) ht]

/-- Actual finite oscillator bath trace on an arbitrarily chosen countable
real Hilbert basis of the stated physical Lebesgue space. -/
theorem finiteKernel_basis_trace {I : Type*} [Countable I]
    (b : HilbertBasis I ℝ (Lp ℝ 2 (volume : Measure (J→ℝ))))
    {Ω : J → ℝ} {t : ℝ} (hΩ : ∀ j, 0<Ω j) (ht : 0<t) :
    (∑' i, ∫⁻ x, ENNReal.ofReal ((∫ y, finiteKernel Ω t x y * b i y)^2)) =
      ENNReal.ofReal (∏ j, (2*Real.sinh (Ω j*(t+t)/2))⁻¹) := by
  have hm (i : I) : AEStronglyMeasurable (fun x => ∫ y, finiteKernel Ω t x y * b i y) volume := by
    have h : AEStronglyMeasurable (fun q : (J→ℝ) × (J→ℝ) => finiteKernel Ω t q.1 q.2 * b i q.2)
        ((volume : Measure (J→ℝ)).prod volume) :=
      (finiteKernel_pair_continuous Ω t).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable (b i)).comp_snd
    exact h.integral_prod_right'
  rw [spatial_parseval_trace volume b (finiteKernel Ω t) (finiteKernel_row_memLp hΩ ht) hm]
  simp_rw [finiteKernel_row_sq hΩ ht]
  rw [← ofReal_integral_eq_lintegral_ofReal (finiteKernel_diag_integrable hΩ (add_pos ht ht))
    (ae_of_all _ fun x => (finiteKernel_pos hΩ (add_pos ht ht) x x).le),
    finiteKernel_diagonal_int hΩ (add_pos ht ht)]

#print axioms finiteKernel_convolution
#print axioms finiteDrivenKernel_trace
#print axioms finiteKernel_basis_trace

end SK.PhysicalRenewal.Mehl
