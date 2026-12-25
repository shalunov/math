module

public import IU1143ChangingTheBaseActualDensityMeasureTransport

@[expose] public section

open MeasureTheory Set Function Filter
open scoped ENNReal NNReal MeasureTheory

namespace InvariantsAndUniversality.MeasureGeometry.ChangingBase1143

noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable (ρ : Measure X) (θ : Measure Y)

private theorem L1_cut_add {f g : Lp ℝ 1 ρ} {C : Set X} :
    (∫ x in C, (f+g) x ∂ρ) = (∫ x in C, f x ∂ρ) + ∫ x in C, g x ∂ρ := by
  calc
    _ = ∫ x in C, (f x + g x) ∂ρ :=
      integral_congr_ae ((ae_mono Measure.restrict_le_self) (Lp.coeFn_add f g))
    _ = _ := integral_add (L1.integrable_coeFn f).integrableOn
      (L1.integrable_coeFn g).integrableOn

private theorem L1_cut_smul (c : ℝ) {f : Lp ℝ 1 ρ} {C : Set X} :
    (∫ x in C, (c • f) x ∂ρ) = c * ∫ x in C, f x ∂ρ := by
  calc
    _ = ∫ x in C, (c • f x) ∂ρ :=
      integral_congr_ae ((ae_mono Measure.restrict_le_self) (Lp.coeFn_smul c f))
    _ = _ := integral_const_mul c (⇑f)

private theorem L1_eq_of_cuts {f g : Lp ℝ 1 ρ}
    (h : ∀ C : Set X, MeasurableSet C → (∫ x in C, f x ∂ρ) = ∫ x in C, g x ∂ρ) :
    f = g := by
  exact Lp.ext (Integrable.ae_eq_of_forall_setIntegral_eq _ _ (L1.integrable_coeFn f)
    (L1.integrable_coeFn g) fun C hC _ => h C hC)

theorem trueDensityL1_add [IsFiniteMeasure ρ] (u v : Measure X) [IsFiniteMeasure u] [IsFiniteMeasure v]
    (hu : u ≪ ρ) (hv : v ≪ ρ) :
    trueDensityL1 ρ (u+v) = trueDensityL1 ρ u + trueDensityL1 ρ v := by
  apply L1_eq_of_cuts ρ
  intro C hC
  rw [trueDensityL1_cut ρ (u+v) (hu.add_left hv) hC, L1_cut_add ρ,
    trueDensityL1_cut ρ u hu hC,trueDensityL1_cut ρ v hv hC,
    measureReal_add_apply (measure_ne_top u C) (measure_ne_top v C)]

theorem trueDensityL1_nnreal_smul [IsFiniteMeasure ρ] (c : ℝ≥0) (u : Measure X)
    [IsFiniteMeasure u] (hu : u ≪ ρ) :
    trueDensityL1 ρ (c • u) = (c : ℝ) • trueDensityL1 ρ u := by
  apply L1_eq_of_cuts ρ
  intro C hC
  rw [trueDensityL1_cut ρ (c • u) (hu.smul_left c) hC,L1_cut_smul ρ c,
    trueDensityL1_cut ρ u hu hC,measureReal_nnreal_smul_apply]

theorem measureOfL1_add_nonnegative {f g : Lp ℝ 1 θ} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    measureOfL1 θ (f+g) = measureOfL1 θ f + measureOfL1 θ g := by
  ext C hC
  apply (measureReal_eq_measureReal_iff (measure_ne_top _ C) (measure_ne_top _ C)).mp
  rw [measureOfL1_cut θ _ (add_nonneg hf hg) hC,
    measureReal_add_apply (measure_ne_top (measureOfL1 θ f) C)
      (measure_ne_top (measureOfL1 θ g) C),
    measureOfL1_cut θ f hf hC,measureOfL1_cut θ g hg hC,L1_cut_add θ]

theorem measureOfL1_nnreal_smul_nonnegative (c : ℝ≥0) {f : Lp ℝ 1 θ} (hf : 0 ≤ f) :
    measureOfL1 θ ((c : ℝ) • f) = c • measureOfL1 θ f := by
  ext C hC
  apply (measureReal_eq_measureReal_iff (measure_ne_top _ C) (measure_ne_top _ C)).mp
  have hs : 0 ≤ (c : ℝ) • f := by
    apply (Lp.coeFn_nonneg _).mp
    filter_upwards [(Lp.coeFn_nonneg f).mpr hf,Lp.coeFn_smul (c : ℝ) f] with x hx he
    exact (mul_nonneg c.2 hx).trans_eq he.symm
  rw [measureOfL1_cut θ _ hs hC,
    measureReal_nnreal_smul_apply,measureOfL1_cut θ f hf hC,L1_cut_smul θ c]

theorem actualTransportedDensityLaw_add [IsFiniteMeasure ρ]
    (U : Lp ℝ 1 ρ →ₗᵢ[ℝ] Lp ℝ 1 θ) (hPos : ∀ f, 0 ≤ f → 0 ≤ U f)
    (u v : Measure X) [IsFiniteMeasure u] [IsFiniteMeasure v] (hu : u ≪ ρ) (hv : v ≪ ρ) :
    actualTransportedDensityLaw ρ θ U (u+v) =
      actualTransportedDensityLaw ρ θ U u + actualTransportedDensityLaw ρ θ U v := by
  unfold actualTransportedDensityLaw
  rw [trueDensityL1_add ρ u v hu hv,map_add,
    measureOfL1_add_nonnegative θ (hPos _ (trueDensityL1_nonneg ρ u))
      (hPos _ (trueDensityL1_nonneg ρ v))]

theorem actualTransportedDensityLaw_nnreal_smul [IsFiniteMeasure ρ]
    (U : Lp ℝ 1 ρ →ₗᵢ[ℝ] Lp ℝ 1 θ) (hPos : ∀ f, 0 ≤ f → 0 ≤ U f)
    (c : ℝ≥0) (u : Measure X) [IsFiniteMeasure u] (hu : u ≪ ρ) :
    actualTransportedDensityLaw ρ θ U (c • u) = c • actualTransportedDensityLaw ρ θ U u := by
  unfold actualTransportedDensityLaw
  rw [trueDensityL1_nnreal_smul ρ c u hu,map_smul,
    measureOfL1_nnreal_smul_nonnegative θ c (hPos _ (trueDensityL1_nonneg ρ u))]

/-- Conversion is genuinely invertible on the full principal
positive measure cone and the nonnegative L¹ cone. -/
theorem measureOfL1_trueDensityL1 [IsFiniteMeasure ρ] (u : Measure X) [IsFiniteMeasure u] (hu : u ≪ ρ) :
    measureOfL1 ρ (trueDensityL1 ρ u) = u := by
  ext C hC
  apply (measureReal_eq_measureReal_iff (measure_ne_top _ C) (measure_ne_top _ C)).mp
  exact (measureOfL1_cut ρ _ (trueDensityL1_nonneg ρ u) hC).trans
    (trueDensityL1_cut ρ u hu hC)

theorem trueDensityL1_measureOfL1 [IsFiniteMeasure ρ] (f : Lp ℝ 1 ρ) (hf : 0 ≤ f) :
    trueDensityL1 ρ (measureOfL1 ρ f) = f := by
  apply L1_eq_of_cuts ρ
  intro C hC
  rw [trueDensityL1_cut ρ _ (measureOfL1_ac ρ f) hC,measureOfL1_cut ρ f hf hC]

#print axioms trueDensityL1_measureOfL1
#print axioms trueDensityL1_add
#print axioms actualTransportedDensityLaw_add
#print axioms actualTransportedDensityLaw_nnreal_smul
end
end InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
