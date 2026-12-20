module

public import SKFiniteModeFockMehler
public import SKMehlerDrivenOperator
public import SKMehlerBridge

@[expose] public section


noncomputable section
open MeasureTheory Filter Set Finset
open scoped ENNReal lp

namespace SK.PhysicalRenewal.Mehl

variable {J : Type*} [Fintype J]

theorem finiteDriven_pair_continuous (Ω f : J→ℝ) (t : ℝ) :
    Continuous (fun q : (J→ℝ)×(J→ℝ) => finiteDrivenKernel Ω f t q.1 q.2) := by
  unfold finiteDrivenKernel
  apply continuous_finsetProd
  intro j _
  unfold drivenKernel kernel exponent
  fun_prop

private theorem drivenKernel_symm (Ω t f x y : ℝ) :
    drivenKernel Ω t f x y = drivenKernel Ω t f y x := by
  unfold drivenKernel
  rw [kernel_symm]

theorem finiteDriven_row_sq {Ω f : J→ℝ} {t : ℝ} (hΩ : ∀j,0<Ω j) (ht : 0<t) (x : J→ℝ) :
    (∫ y, finiteDrivenKernel Ω f t x y ^ 2) = finiteDrivenKernel Ω f (t+t) x x := by
  unfold finiteDrivenKernel
  simp_rw [pow_two,←Finset.prod_mul_distrib]
  rw [integral_fintype_prod_volume_eq_prod
    (fun (j : J) (y : ℝ) => drivenKernel (Ω j) t (f j) (x j) y *
      drivenKernel (Ω j) t (f j) (x j) y)]
  apply Finset.prod_congr rfl
  intro j _
  have hs := drivenKernel_convolution (hΩ j) ht ht (f j) (x j) (x j)
  simpa only [drivenKernel_symm (Ω j) t (f j) _ (x j)] using hs

private theorem finiteDriven_pos {Ω f : J→ℝ} {t : ℝ} (hΩ : ∀ j,0<Ω j) (ht : 0<t)
    (x y : J→ℝ) : 0 < finiteDrivenKernel Ω f t x y := by
  unfold finiteDrivenKernel
  apply Finset.prod_pos
  intro j _
  unfold drivenKernel
  exact mul_pos (Real.exp_pos _) (kernel_pos (hΩ j) ht _ _)

set_option maxHeartbeats 450000 in
theorem finiteDriven_row_memLp {Ω f : J→ℝ} {t : ℝ}
    (hΩ : ∀ j, 0<Ω j) (ht : 0<t) (x : J→ℝ) :
    MemLp (finiteDrivenKernel Ω f t x) 2 volume := by
  have hc : Continuous (finiteDrivenKernel Ω f t x) := by
    unfold finiteDrivenKernel
    apply continuous_finsetProd
    intro j _
    unfold drivenKernel kernel exponent
    fun_prop
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
  apply Integrable.of_integral_ne_zero
  rw [finiteDriven_row_sq hΩ ht]
  exact (finiteDriven_pos hΩ (add_pos ht ht) x x).ne'

private theorem finiteDriven_diag_integrable {Ω f : J→ℝ} {t : ℝ}
    (hΩ : ∀j,0<Ω j) (ht : 0<t) : Integrable (fun x => finiteDrivenKernel Ω f t x x) := by
  apply Integrable.of_integral_ne_zero
  rw [finiteDrivenKernel_trace hΩ ht]
  apply (Finset.prod_pos ?_).ne'
  intro j _
  have hj := hΩ j
  have hs : 0 < Real.sinh (Ω j*t/2) := Real.sinh_pos_iff.mpr (by positivity)
  positivity

def finiteDrivenL2Kernel {Ω : J→ℝ} {t : ℝ} (hΩ : ∀j,0<Ω j) (ht : 0<t) (f : J→ℝ) :
    PhysicalL2Kernel (volume : Measure (J→ℝ)) where
  K := finiteDrivenKernel Ω f t
  row := finiteDriven_row_memLp hΩ ht
  jointly := (finiteDriven_pair_continuous Ω f t).aestronglyMeasurable
  diag := by
    simp_rw [finiteDriven_row_sq hΩ ht]
    exact finiteDriven_diag_integrable hΩ (add_pos ht ht)

def finiteDrivenHeatOp {Ω : J→ℝ} {t : ℝ} (hΩ : ∀j,0<Ω j) (ht : 0<t) (f : J→ℝ) :
    FiniteBathSpatial J →L[ℝ] FiniteBathSpatial J := (finiteDrivenL2Kernel hΩ ht f).operator

def drivenZ (Ω f : J→ℝ) (t : ℝ) (z : J→ℝ) (j : J) : ℝ :=
  Real.exp (-(Ω j*t))*(z j-oscillatorCoordinateScale (Ω j)*center (Ω j) (f j)) +
    oscillatorCoordinateScale (Ω j)*center (Ω j) (f j)

def drivenExp (Ω f : J→ℝ) (t : ℝ) (z : J→ℝ) (j : J) : ℝ :=
  t*(f j)^2/(2*(Ω j)^2) - Ω j*t/2 +
    Ω j*center (Ω j) (f j)*(1-Real.exp (-(Ω j*t)))*
       (z j/oscillatorCoordinateScale (Ω j)-center (Ω j) (f j))/2

private theorem scalarDrivenPhysical_coherent {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t) (f x z : ℝ) :
    (∫ y, drivenKernel Ω t f x y * singleSpatialTest Ω z y) =
      Real.exp (t*f^2/(2*Ω^2) - Ω*t/2 +
        Ω*center Ω f*(1-Real.exp (-(Ω*t)))*(z/oscillatorCoordinateScale Ω-center Ω f)/2) *
      singleSpatialTest Ω (Real.exp (-(Ω*t))*(z-oscillatorCoordinateScale Ω*center Ω f)+
        oscillatorCoordinateScale Ω*center Ω f) x := by
  unfold singleSpatialTest
  simp_rw [mul_left_comm (drivenKernel Ω t f x _) (spatialCoherentScale Ω) _,integral_const_mul]
  rw [drivenKernel_coherent hΩ ht]
  have hS : oscillatorCoordinateScale Ω ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hz :
      (Real.exp (-(Ω*t))*(z-oscillatorCoordinateScale Ω*center Ω f)+
        oscillatorCoordinateScale Ω*center Ω f)/oscillatorCoordinateScale Ω =
      Real.exp (-(Ω*t))*(z/oscillatorCoordinateScale Ω-center Ω f)+center Ω f := by
    field_simp [hS]
  rw [hz]
  ring

theorem finiteDriven_kernel_coherent {Ω : J→ℝ} {t : ℝ} (hΩ : ∀j,0<Ω j) (ht : 0<t)
    (f x z : J→ℝ) :
    (∫ y, finiteDrivenKernel Ω f t x y * finiteSpatialTest Ω z y) =
      Real.exp (∑ j, drivenExp Ω f t z j) * finiteSpatialTest Ω (drivenZ Ω f t z) x := by
  unfold finiteDrivenKernel finiteSpatialTest
  simp_rw [←Finset.prod_mul_distrib]
  rw [integral_fintype_prod_volume_eq_prod
    (fun (j : J) (y : ℝ) => drivenKernel (Ω j) t (f j) (x j) y *
      singleSpatialTest (Ω j) (z j) y)]
  simp_rw [scalarDrivenPhysical_coherent (hΩ _) ht,Finset.prod_mul_distrib,←Real.exp_sum]
  rfl

theorem finiteDrivenHeatOp_coherent {Ω : J→ℝ} {t : ℝ} (hΩ : ∀j,0<Ω j) (ht : 0<t)
    (f z : J→ℝ) :
    finiteDrivenHeatOp hΩ ht f (finiteSpatialLp hΩ z) =
      Real.exp (∑ j, drivenExp Ω f t z j) • finiteSpatialLp hΩ (drivenZ Ω f t z) := by
  let c := Real.exp (∑ j, drivenExp Ω f t z j)
  let z' := drivenZ Ω f t z
  have h₁ := (finiteDrivenL2Kernel hΩ ht f).operator_ae (finiteSpatialLp hΩ z)
  have h₂ := (Lp.coeFn_smul c (finiteSpatialLp hΩ z')).trans
    ((finiteSpatialLp_ae hΩ z').const_smul c)
  have h₃ (x : J→ℝ) :
      (∫ y, finiteDrivenKernel Ω f t x y * finiteSpatialLp hΩ z y) =
        ∫ y, finiteDrivenKernel Ω f t x y * finiteSpatialTest Ω z y := by
    apply integral_congr_ae
    filter_upwards [finiteSpatialLp_ae hΩ z] with y hy
    rw [hy]
  apply Lp.ext
  filter_upwards [h₁,h₂] with x h₁x h₂x
  change (finiteDrivenL2Kernel hΩ ht f).operator (finiteSpatialLp hΩ z) x =
    (c • finiteSpatialLp hΩ z' : FiniteBathSpatial J) x
  rw [h₁x,h₂x]
  change (∫ y, finiteDrivenKernel Ω f t x y * finiteSpatialLp hΩ z y) = _
  rw [h₃]
  exact finiteDriven_kernel_coherent hΩ ht f x z

/-- The actual finite-mode driven kernel carried back to occupation space on
every concrete coherent probe, using the same normalized free-bath unitary. -/
theorem finiteMode_driven_coherent {Ω : J→ℝ} {t : ℝ} (hΩ : ∀j,0<Ω j) (ht : 0<t)
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (hU : ∀ z, U (finiteFockCoherent z) = finiteSpatialLp hΩ z) (f z : J→ℝ) :
    U.symm (finiteDrivenHeatOp hΩ ht f (U (finiteFockCoherent z))) =
      Real.exp (∑ j, drivenExp Ω f t z j) • finiteFockCoherent (drivenZ Ω f t z) := by
  rw [hU,finiteDrivenHeatOp_coherent,map_smul,←hU,U.symm_apply_apply]

#print axioms finiteDriven_row_sq
#print axioms finiteDriven_kernel_coherent
#print axioms finiteMode_driven_coherent

end SK.PhysicalRenewal.Mehl
