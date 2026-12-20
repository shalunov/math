module

public import SKScalarFockMehlerMatch
public import SKProjectedLaplaceTotal
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

@[expose] public section


noncomputable section
open MeasureTheory Filter Set Finset
open scoped ENNReal InnerProductSpace

namespace SK.PhysicalRenewal.Mehl

variable {J : Type*} [Fintype J]

def singleSpatialTest (Ω z x : ℝ) : ℝ :=
  spatialCoherentScale Ω * coherentTest Ω (z/oscillatorCoordinateScale Ω) x

def finiteSpatialTest (Ω z x : J → ℝ) : ℝ := ∏ j, singleSpatialTest (Ω j) (z j) (x j)

theorem singleSpatial_repr {Ω : ℝ} (hΩ : 0<Ω) (z : ℝ) :
    normalizedSpatialCoherent Ω hΩ z =ᵐ[volume] singleSpatialTest Ω z :=
  (Lp.coeFn_smul (spatialCoherentScale Ω)
    (coherentLp Ω hΩ (z/oscillatorCoordinateScale Ω))).trans
      ((coherentLp_ae Ω hΩ (z/oscillatorCoordinateScale Ω)).const_smul _)

private theorem singleSpatial_gram {Ω : ℝ} (hΩ : 0<Ω) (z w : ℝ) :
    (∫ x, singleSpatialTest Ω z x * singleSpatialTest Ω w x) = Real.exp (z*w) := by
  rw [←normalizedSpatialCoherent_inner Ω hΩ,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [singleSpatial_repr hΩ z,singleSpatial_repr hΩ w] with x hz hw
  rw [Real.inner_apply,hz,hw]

theorem finiteSpatial_gram {Ω : J → ℝ} (hΩ : ∀ j, 0<Ω j) (z w : J → ℝ) :
    (∫ x, finiteSpatialTest Ω z x * finiteSpatialTest Ω w x) =
      Real.exp (∑ j, z j*w j) := by
  unfold finiteSpatialTest
  simp_rw [←Finset.prod_mul_distrib]
  rw [integral_fintype_prod_volume_eq_prod
    (fun (j : J) (x : ℝ) => singleSpatialTest (Ω j) (z j) x * singleSpatialTest (Ω j) (w j) x)]
  simp_rw [singleSpatial_gram (hΩ _)]
  rw [Real.exp_sum]

theorem finiteSpatial_memLp {Ω : J → ℝ} (hΩ : ∀ j, 0<Ω j) (z : J → ℝ) :
    MemLp (finiteSpatialTest Ω z) 2 volume := by
  have hc : Continuous (finiteSpatialTest Ω z) := by
    unfold finiteSpatialTest
    apply continuous_finsetProd
    intro j _
    unfold singleSpatialTest coherentTest
    fun_prop
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
  apply Integrable.of_integral_ne_zero
  rw [show (∫ x, finiteSpatialTest Ω z x ^ 2) =
      ∫ x, finiteSpatialTest Ω z x * finiteSpatialTest Ω z x from by simp only [pow_two],
    finiteSpatial_gram hΩ]
  exact (Real.exp_pos _).ne'

private theorem singleSpatial_source {Ω : ℝ} (hΩ : 0<Ω) (a x : ℝ) :
    singleSpatialTest Ω 0 x * Real.exp (a*x) =
      Real.exp (a^2/(4*Ω)) * singleSpatialTest Ω (a*oscillatorCoordinateScale Ω/Ω) x := by
  have hd : oscillatorCoordinateScale Ω ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have he : a*oscillatorCoordinateScale Ω/Ω/oscillatorCoordinateScale Ω = a/Ω := by
    field_simp [hΩ.ne',hd]
  unfold singleSpatialTest
  rw [zero_div,he]
  unfold coherentTest
  rw [mul_assoc,←Real.exp_add,mul_left_comm (Real.exp _) (spatialCoherentScale Ω),←Real.exp_add]
  congr 2
  field_simp [hΩ.ne']
  ring

private theorem eval_linear_coords [DecidableEq J] (L : (J→ℝ) →L[ℝ] ℝ) (x : J→ℝ) :
    L x = ∑ j, L (Pi.single j (1:ℝ)) * x j := by
  rw [← L.sum_comp_single]
  apply Finset.sum_congr rfl
  intro j _
  have hu : Pi.single j (x j) = (x j) • Pi.single j (1:ℝ) := by
    ext i
    by_cases hi : i=j
    · subst i
      simp
    · simp [Pi.single_eq_of_ne hi]
  change L (Pi.single j (x j)) = _
  rw [hu,map_smul,smul_eq_mul,mul_comm]

/-- Totality in the original finite Cartesian physical bath, proved by
genuine real directional Laplace determination, with no product-basis
completeness premise. -/
theorem finiteSpatial_total {Ω : J → ℝ} (hΩ : ∀ j, 0<Ω j)
    {u : (J→ℝ) → ℝ} (hu : MemLp u 2 volume)
    (hz : ∀ z : J→ℝ, (∫ x, u x * finiteSpatialTest Ω z x) = 0) :
    u =ᵐ[volume] 0 := by
  classical
  let f (x : J→ℝ) := u x * finiteSpatialTest Ω 0 x
  let a (L : (J→ℝ) →L[ℝ] ℝ) (j : J) := L (Pi.single j (1:ℝ))
  let z (L : (J→ℝ) →L[ℝ] ℝ) (j : J) := a L j * oscillatorCoordinateScale (Ω j)/Ω j
  let M (L : (J→ℝ) →L[ℝ] ℝ) := ∏ j, Real.exp ((a L j)^2/(4*Ω j))
  have hpt (L : (J→ℝ) →L[ℝ] ℝ) (x : J→ℝ) :
      f x * Real.exp (L x) = M L * (u x * finiteSpatialTest Ω (z L) x) := by
    rw [eval_linear_coords L,Real.exp_sum]
    unfold f finiteSpatialTest M z
    simp only [Pi.zero_apply,mul_assoc]
    rw [←Finset.prod_mul_distrib]
    simp_rw [singleSpatial_source (hΩ _),Finset.prod_mul_distrib]
    unfold a
    ring
  have hI (L : (J→ℝ) →L[ℝ] ℝ) : Integrable (fun x => f x * Real.exp (L x)) volume := by
    simp_rw [hpt]
    exact (hu.integrable_mul (finiteSpatial_memLp hΩ (z L))).const_mul _
  have hZ (L : (J→ℝ) →L[ℝ] ℝ) : (∫ x, f x * Real.exp (L x)) = 0 := by
    simp_rw [hpt,integral_const_mul,hz,mul_zero]
  filter_upwards [density_zero_of_all_linear_laplace volume hI hZ] with x hx
  have hp : 0 < finiteSpatialTest Ω 0 x := by
    unfold finiteSpatialTest
    apply Finset.prod_pos
    intro j _
    unfold singleSpatialTest spatialCoherentScale coherentTest
    have ho := hΩ j
    positivity
  change u x * finiteSpatialTest Ω 0 x = 0 at hx
  exact (mul_eq_zero.mp hx).resolve_right hp.ne'

#print axioms finiteSpatial_gram
#print axioms finiteSpatial_memLp
#print axioms finiteSpatial_total

end SK.PhysicalRenewal.Mehl
