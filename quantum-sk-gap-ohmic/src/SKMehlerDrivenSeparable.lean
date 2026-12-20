module

public import SKMehlerCycleGaussian
public import SKSpinDiagonalHeat
public import SKSeparablePhysicalKernel
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section


noncomputable section
open Set Filter Finset MeasureTheory
open scoped ENNReal

namespace SK.PhysicalRenewal.Mehl

/-- Exact translated physical Mehler kernel admits a two-sided separable
Gaussian envelope, obtained from its verified one-sided estimate and
genuine endpoint symmetry, not an assumption on a discarded variable. -/
theorem driven_mehler_two_sided_weight {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t) (f x y : ℝ) :
    drivenKernel Ω t f x y ≤ drivenCycleGaussianPrefactor Ω t f*
      Real.exp (-(diagRate Ω t/8)*x^2)*Real.exp (-(diagRate Ω t/8)*y^2) := by
  let C := drivenCycleGaussianPrefactor Ω t f
  let a := diagRate Ω t/8
  have hC : 0≤C := drivenCycleGaussianPrefactor_nonneg f
  have hL := driven_cycle_gaussian_bound hΩ ht f x y
  have hR := driven_cycle_gaussian_bound hΩ ht f y x
  have hsym : drivenKernel Ω t f y x=drivenKernel Ω t f x y := by
    unfold drivenKernel
    rw [kernel_symm]
  rw [hsym] at hR
  have hpos : 0≤drivenKernel Ω t f x y := by
    unfold drivenKernel
    exact mul_nonneg (Real.exp_pos _).le (kernel_pos hΩ ht _ _).le
  apply (sq_le_sq₀ hpos (mul_nonneg (mul_nonneg hC (Real.exp_pos _).le) (Real.exp_pos _).le)).mp
  rw [pow_two]
  calc
    _ ≤ (C*Real.exp (-(diagRate Ω t/4)*x^2))*(C*Real.exp (-(diagRate Ω t/4)*y^2)) :=
      mul_le_mul hL hR hpos (mul_nonneg hC (Real.exp_pos _).le)
    _ = _ := by
      rw [mul_pow,mul_pow,pow_two (Real.exp (-a*x^2)),pow_two (Real.exp (-a*y^2)),
        ←Real.exp_add,←Real.exp_add,show -(diagRate Ω t/4)*x^2=(-a*x^2)+(-a*x^2) by unfold a; ring,
        show -(diagRate Ω t/4)*y^2=(-a*y^2)+(-a*y^2) by unfold a; ring]
      ring

variable {J : Type*} [Fintype J]

def gaussianCalendarWeight (a : J→ℝ) (x : J→ℝ) : ℝ :=
  ∏ j,Real.exp (-(a j)*(x j)^2)

theorem gaussianCalendarWeight_nonneg (a : J→ℝ) (x : J→ℝ) : 0≤gaussianCalendarWeight a x :=
  Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le

theorem gaussianCalendarWeight_meas (a : J→ℝ) : Measurable (gaussianCalendarWeight a) := by
  apply Continuous.measurable
  unfold gaussianCalendarWeight
  apply continuous_finsetProd
  intro j _
  fun_prop

theorem gaussianCalendarWeight_memLp (a : J→ℝ) (ha : ∀j,0<a j) :
    MemLp (gaussianCalendarWeight a) 2 (volume : Measure (J→ℝ)) := by
  apply (memLp_two_iff_integrable_sq (gaussianCalendarWeight_meas a).aestronglyMeasurable).mpr
  have h (j : J) : Integrable (fun x : ℝ => Real.exp (-(2*a j)*x^2)) :=
    integrable_exp_neg_mul_sq (by have := ha j; positivity)
  have hi := Integrable.fintype_prod (μ:=fun _ : J => (volume : Measure ℝ)) h
  refine hi.congr (ae_of_all _ fun x => ?_)
  simp only [gaussianCalendarWeight,← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro j _
  rw [pow_two (Real.exp _),←Real.exp_add]
  congr 1
  ring

/-- Original d-mode driven Gaussian kernel in the common weighted class.
A single positive weight can be chosen for all segments of any fixed
finite positive-length calendar. No uniform long-interval bound is
inferred from this fixed-calendar membership. -/
def finiteDrivenBoundedPhysical {Ω : J→ℝ} {t : ℝ} (hΩ : ∀j,0<Ω j) (ht : 0<t)
    (f a : J→ℝ) (ha : ∀ j,a j≤diagRate (Ω j) t/8) :
    BoundedPhysicalKernel (gaussianCalendarWeight a) where
  value := finiteDrivenKernel Ω f t
  jointly := by
    apply Continuous.measurable
    unfold finiteDrivenKernel
    apply continuous_finsetProd
    intro j _
    unfold drivenKernel kernel exponent
    fun_prop
  bound := ∏ j, drivenCycleGaussianPrefactor (Ω j) t (f j)
  nonneg := Finset.prod_nonneg fun j _ => drivenCycleGaussianPrefactor_nonneg (f j)
  dom x y := by
    unfold finiteDrivenKernel gaussianCalendarWeight
    have hpos (j : J) : 0≤drivenKernel (Ω j) t (f j) (x j) (y j) := by
      unfold drivenKernel
      exact mul_nonneg (Real.exp_pos _).le (kernel_pos (hΩ j) ht _ _).le
    rw [abs_of_nonneg (Finset.prod_nonneg fun j _ => hpos j),←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
    apply Finset.prod_le_prod₀
    · exact fun j _ => hpos j
    · intro j _
      refine (driven_mehler_two_sided_weight (hΩ j) ht (f j) (x j) (y j)).trans ?_
      have hB (v : ℝ) : Real.exp (-(diagRate (Ω j) t/8)*v^2)≤Real.exp (-(a j)*v^2) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (ha j)) (sq_nonneg _))
      have hc := drivenCycleGaussianPrefactor_nonneg (Ω:=Ω j) (t:=t) (f j)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hB _) hc) (hB _) (Real.exp_pos _).le
        (mul_nonneg hc (Real.exp_pos _).le)

#print axioms finiteDrivenBoundedPhysical
end SK.PhysicalRenewal.Mehl
