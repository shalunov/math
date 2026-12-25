module

public import Solution
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

@[expose] public section
open MeasureTheory Set Function Filter
open scoped ENNReal NNReal MeasureTheory

namespace InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable (ρ : Measure X) (θ : Measure Y)

theorem density_integrable (u : Measure X) [IsFiniteMeasure u] :
    Integrable (fun x => (u.rnDeriv ρ x).toReal) ρ :=
  integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable
    (Measure.lintegral_rnDeriv_lt_top _ _).ne

def trueDensityL1 (u : Measure X) [IsFiniteMeasure u] : Lp ℝ 1 ρ :=
  (density_integrable ρ u).toL1 _

theorem trueDensityL1_nonneg (u : Measure X) [IsFiniteMeasure u] :
    0 ≤ trueDensityL1 ρ u := by
  apply (Lp.coeFn_nonneg _).mp
  unfold trueDensityL1
  filter_upwards [(density_integrable ρ u).coeFn_toL1] with x h
  change 0 ≤ ((density_integrable ρ u).toL1 _) x
  rw [h]
  exact ENNReal.toReal_nonneg

theorem trueDensityL1_cut [IsFiniteMeasure ρ] (u : Measure X) [IsFiniteMeasure u]
    (hu : u ≪ ρ) {C : Set X} (hC : MeasurableSet C) :
    (∫ x in C, trueDensityL1 ρ u x ∂ρ) = u.real C :=
  (integral_congr_ae (ae_restrict_of_ae (density_integrable ρ u).coeFn_toL1)).trans
    (Measure.setIntegral_toReal_rnDeriv' hu hC)

def measureOfL1 (f : Lp ℝ 1 ρ) : Measure X := ρ.withDensity (fun x => ENNReal.ofReal (f x))

instance measureOfL1_finite (f : Lp ℝ 1 ρ) : IsFiniteMeasure (measureOfL1 ρ f) :=
  isFiniteMeasure_withDensity_ofReal (L1.integrable_coeFn f).2

theorem measureOfL1_ac (f : Lp ℝ 1 ρ) : measureOfL1 ρ f ≪ ρ :=
  withDensity_absolutelyContinuous _ _

theorem measureOfL1_cut (f : Lp ℝ 1 ρ) (hf : 0 ≤ f) {C : Set X} (hC : MeasurableSet C) :
    (measureOfL1 ρ f).real C = ∫ x in C, f x ∂ρ := by
  rw [measureReal_def, measureOfL1, withDensity_apply _ hC]
  exact (integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae ((Lp.coeFn_nonneg f).mpr hf))
    (L1.integrable_coeFn f).1.restrict).symm

set_option maxHeartbeats 800000 in
/-- Jordan decomposition of a signed density via its positive and negative parts. -/
theorem vectorDensity_variation_norm (f : Lp ℝ 1 ρ) :
    SignedMeasure.totalVariation (ρ.withDensityᵥ ⇑f) univ = ENNReal.ofReal ‖f‖ := by
  let v := fun x => ENNReal.ofReal (-f x)
  let : IsFiniteMeasure (ρ.withDensity v) :=
    isFiniteMeasure_withDensity_ofReal (L1.integrable_coeFn f).neg.2
  let J : JordanDecomposition X :=
    ⟨measureOfL1 ρ f, ρ.withDensity v, withDensity_ofReal_mutuallySingular (L1.stronglyMeasurable_coeFn f).measurable⟩
  have hJ : SignedMeasure.toJordanDecomposition (ρ.withDensityᵥ ⇑f) = J := by
    apply SignedMeasure.toJordanDecomposition_eq
    exact withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part (L1.integrable_coeFn f)
  rw [SignedMeasure.totalVariation,hJ,Measure.add_apply,L1.ofReal_norm_eq_lintegral]
  change measureOfL1 ρ f univ + ρ.withDensity v univ = _
  rw [measureOfL1,withDensity_apply _ MeasurableSet.univ,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,← lintegral_add_left (L1.stronglyMeasurable_coeFn f).measurable.ennreal_ofReal]
  apply lintegral_congr
  intro x
  change ENNReal.ofReal (f x) + ENNReal.ofReal (-f x) = ‖f x‖ₑ
  rw [← ofReal_norm,Real.norm_eq_abs]
  rcases le_total 0 (f x) with h|h
  · rw [abs_of_nonneg h,ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h),add_zero]
  · rw [abs_of_nonpos h,ENNReal.ofReal_of_nonpos h,zero_add]

private theorem signed_of_density (f : Lp ℝ 1 ρ) (u : Measure X) [IsFiniteMeasure u]
    (h : ∀ C : Set X, MeasurableSet C → (∫ x in C, f x ∂ρ) = u.real C) :
    ρ.withDensityᵥ ⇑f = u.toSignedMeasure := by
  ext C hC
  rw [withDensityᵥ_apply (L1.integrable_coeFn f) hC,Measure.toSignedMeasure_apply_measurable hC]
  exact h C hC

private theorem distance_of_densities (f g : Lp ℝ 1 ρ) (u v : Measure X)
    [IsFiniteMeasure u] [IsFiniteMeasure v]
    (hu : ρ.withDensityᵥ ⇑f = u.toSignedMeasure) (hv : ρ.withDensityᵥ ⇑g = v.toSignedMeasure) :
    (u.toSignedMeasure - v.toSignedMeasure).totalVariation univ = ENNReal.ofReal ‖f-g‖ := by
  have hs : ρ.withDensityᵥ ⇑(f-g) = u.toSignedMeasure - v.toSignedMeasure :=
    (WithDensityᵥEq.congr_ae (Lp.coeFn_sub f g)).trans
      ((withDensityᵥ_sub (L1.integrable_coeFn f) (L1.integrable_coeFn g)).trans
        (congrArg₂ (· - ·) hu hv))
  rw [← hs,vectorDensity_variation_norm]

variable (U : Lp ℝ 1 ρ →ₗᵢ[ℝ] Lp ℝ 1 θ)

def actualTransportedDensityLaw (u : Measure X) [IsFiniteMeasure u] : Measure Y :=
  measureOfL1 θ (U (trueDensityL1 ρ u))

instance actualTransportedDensityLaw_finite (u : Measure X) [IsFiniteMeasure u] :
    IsFiniteMeasure (actualTransportedDensityLaw ρ θ U u) :=
  measureOfL1_finite θ _

theorem actualTransportedDensityLaw_ac (u : Measure X) [IsFiniteMeasure u] :
    actualTransportedDensityLaw ρ θ U u ≪ θ :=
  measureOfL1_ac θ _

theorem actualTransportedDensityLaw_TV [IsFiniteMeasure ρ] (hPos : ∀ f,0 ≤ f → 0 ≤ U f)
    (u v : Measure X) [IsFiniteMeasure u] [IsFiniteMeasure v] (hu : u ≪ ρ) (hv : v ≪ ρ) :
    ((actualTransportedDensityLaw ρ θ U u).toSignedMeasure -
      (actualTransportedDensityLaw ρ θ U v).toSignedMeasure).totalVariation univ =
      (u.toSignedMeasure - v.toSignedMeasure).totalVariation univ := by
  have H (a : Measure X) [IsFiniteMeasure a] : θ.withDensityᵥ ⇑(U (trueDensityL1 ρ a)) =
      (actualTransportedDensityLaw ρ θ U a).toSignedMeasure :=
    signed_of_density θ _ _ fun _ hC =>
      (measureOfL1_cut θ _ (hPos _ (trueDensityL1_nonneg ρ a)) hC).symm
  rw [distance_of_densities θ _ _ _ _ (H u) (H v), ← map_sub,U.norm_map]
  exact (distance_of_densities ρ _ _ u v
    (signed_of_density ρ _ _ fun _ hC => trueDensityL1_cut ρ u hu hC)
    (signed_of_density ρ _ _ fun _ hC => trueDensityL1_cut ρ v hv hC)).symm

#print axioms trueDensityL1_cut
#print axioms measureOfL1_cut
#print axioms vectorDensity_variation_norm
#print axioms actualTransportedDensityLaw_TV
end
end InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
