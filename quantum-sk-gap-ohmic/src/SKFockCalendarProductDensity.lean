module

public import SKFockNormalizedEndpointGaussian
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section


noncomputable section

namespace SK.PhysicalRenewal.Mehl

open MeasureTheory Finset Filter
open scoped NNReal ENNReal Topology
variable {m : ℕ} {J : Type*} [Fintype J]

def actualNormalizedCalendarWeight (Ω : ℝ) (d f : Fin (m+1)→ℝ)
    (x : Fin (m+1)→ℝ) : ℝ :=
  (∫ y,cubicDrivenEndpointWeight Ω d f y)⁻¹*cubicDrivenEndpointWeight Ω d f x

private theorem normalizedCalendar_weight_nonneg {Ω : ℝ} (hΩ : 0<Ω) (d f : Fin (m+1)→ℝ)
    (hd : ∀ i,0<d i) (x : Fin (m+1)→ℝ) :
    0≤actualNormalizedCalendarWeight Ω d f x :=
  mul_nonneg (inv_nonneg.mpr (cubic_driven_partition_pos hΩ d f hd).le)
    (cubic_driven_weight_pos hΩ d f hd x).le

private theorem normalizedCalendar_weight_integrable {Ω : ℝ} (hΩ : 0<Ω) (d f : Fin (m+1)→ℝ)
    (hd : ∀ i,0<d i) : Integrable (actualNormalizedCalendarWeight Ω d f) := by
  have hi : Integrable (cubicDrivenEndpointWeight Ω d f) := by
    by_contra h
    exact (cubic_driven_partition_pos hΩ d f hd).ne' (integral_undef h)
  exact hi.const_mul _

theorem actualCalendar_law_eq_density {Ω : ℝ} (hΩ : 0<Ω) (d f : Fin (m+1)→ℝ)
    (hd : ∀ i,0<d i) :
    cubicEndpointLaw Ω d f =
      volume.withDensity (fun x=>ENNReal.ofReal (actualNormalizedCalendarWeight Ω d f x)) := by
  rw [cubicEndpointLaw,←withDensity_smul' _ _ (ENNReal.inv_ne_top.mpr
    (ENNReal.ofReal_ne_zero_iff.mpr (cubic_driven_partition_pos hΩ d f hd)))]
  congr 1
  funext x
  change (ENNReal.ofReal (∫ y,cubicDrivenEndpointWeight Ω d f y))⁻¹*
    ENNReal.ofReal (cubicDrivenEndpointWeight Ω d f x) =
      ENNReal.ofReal ((∫ y,cubicDrivenEndpointWeight Ω d f y)⁻¹*cubicDrivenEndpointWeight Ω d f x)
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr (cubic_driven_partition_pos hΩ d f hd).le),
    ENNReal.ofReal_inv_of_pos (cubic_driven_partition_pos hΩ d f hd)]

/-- The independent-looking conditional product is the actual factorized
physical calendar density, checked on all measurable rectangles and
extended as equality of normalized measures. No independence assumption
on the spin calendar itself enters. -/
theorem actual_calendar_modes_product_density {Ω : J→ℝ} (hΩ : ∀ j,0<Ω j)
    (d : Fin (m+1)→ℝ) (hd : ∀ i,0<d i) (f : J→Fin (m+1)→ℝ) :
    Measure.pi (fun j=>cubicEndpointLaw (Ω j) d (f j)) =
      volume.withDensity (fun x : J→Fin (m+1)→ℝ =>
        ENNReal.ofReal (∏ j,actualNormalizedCalendarWeight (Ω j) d (f j) (x j))) := by
  classical
  let ν (j : J) := cubicEndpointLaw (Ω j) d (f j)
  let T (j : J) := actualNormalizedCalendarWeight (Ω j) d (f j)
  let _ (j : J) : IsProbabilityMeasure (ν j) := cubic_endpoint_law_probability (hΩ j) d (f j) hd
  change Measure.pi ν = _
  apply Measure.pi_eq
  intro s hs
  have hpos (j : J) (x : Fin (m+1)→ℝ) : 0≤T j x :=
    normalizedCalendar_weight_nonneg (hΩ j) d (f j) hd x
  have hInt (j : J) : Integrable (T j) ((volume : Measure (Fin (m+1)→ℝ)).restrict (s j)) :=
    (normalizedCalendar_weight_integrable (hΩ j) d (f j) hd).restrict
  have hProd : Integrable (fun x : J→Fin (m+1)→ℝ=>∏ j,T j (x j))
      (Measure.pi (fun j=>(volume : Measure (Fin (m+1)→ℝ)).restrict (s j))) :=
    Integrable.fintype_prod hInt
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  change (∫⁻ x : J→Fin (m+1)→ℝ,ENNReal.ofReal (∏ j,T j (x j))
    ∂(Measure.pi (fun _ : J=>(volume : Measure (Fin (m+1)→ℝ)))).restrict (Set.univ.pi s))=_
  rw [Measure.restrict_pi_pi,
    ←ofReal_integral_eq_lintegral_ofReal hProd (ae_of_all _ (fun x=>prod_nonneg (fun j _=>hpos j (x j)))),
    integral_fintype_prod_eq_prod,ENNReal.ofReal_prod_of_nonneg
      (fun j _=>integral_nonneg (hpos j))]
  apply Finset.prod_congr rfl
  intro j _
  rw [ofReal_integral_eq_lintegral_ofReal (hInt j) (ae_of_all _ (hpos j))]
  rw [show ν j=volume.withDensity (fun x=>ENNReal.ofReal (T j x)) from
    actualCalendar_law_eq_density (hΩ j) d (f j) hd, withDensity_apply _ (hs j)]

end SK.PhysicalRenewal.Mehl

#print axioms SK.PhysicalRenewal.Mehl.actual_calendar_modes_product_density
