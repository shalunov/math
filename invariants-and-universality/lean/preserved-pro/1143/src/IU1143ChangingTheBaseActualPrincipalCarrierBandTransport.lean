module

public import IU1143ChangingTheBasePositiveDensityCarrierAlgebra
public import IU1143ChangingTheBaseGridCompletion
import Mathlib.Tactic.Linarith

@[expose] public section

open MeasureTheory Set Function Filter
open scoped ENNReal NNReal MeasureTheory

namespace InvariantsAndUniversality.MeasureGeometry.ChangingBase1143

open InvariantsAndUniversality.StatisticalExperiments
noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable (ρ : Measure X) [IsFiniteMeasure ρ] (θ : Measure Y)
variable (U : Lp ℝ 1 ρ →ₗᵢ[ℝ] Lp ℝ 1 θ)
variable (hInt : ∀ f, (∫ y, U f y ∂θ) = ∫ x, f x ∂ρ)

omit [IsFiniteMeasure ρ] in
theorem abs_preserving_of_integral_isometry
    (hI : ∀ f, (∫ y, U f y ∂θ) = ∫ x, f x ∂ρ) :
    (∀ f, 0 ≤ U f ↔ 0 ≤ f) ∧ (∀ f, U |f| = |U f|) := by
  obtain ⟨hMono,hAbs,_,_⟩ := original_sameU_lattice_of_totalMarkedIntegral U hI
  refine ⟨fun f => ⟨fun h => ?_,fun h => ?_⟩,hAbs⟩
  · have he : |f| = f := U.injective ((hAbs f).trans (abs_of_nonneg h))
    exact (abs_nonneg _).trans_eq he
  · simpa only [map_zero] using hMono h

theorem singletonGeneratedBand_ac {V : Type*} [MeasurableSpace V]
    {a b : Measure V} (h : CountablyGeneratedAC (fun _ : Unit => a) b) : b ≪ a := by
  obtain ⟨K,_,hK⟩ := h
  exact hK.trans
    (Measure.absolutelyContinuous_sum_left fun _ : K => Measure.AbsolutelyContinuous.rfl)

theorem singletonGeneratedBand_of_ac {V : Type*} [MeasurableSpace V]
    {a b : Measure V} (h : b ≪ a) : CountablyGeneratedAC (fun _ : Unit => a) b :=
  (CountablyGeneratedAC.generator (fun _ : Unit => a) ()).trans_ac h

theorem singletonBandPart_ac (u : Measure X) [IsFiniteMeasure u] :
    finiteBandPart (fun _ : Unit => ρ) u ≪ ρ :=
  singletonGeneratedBand_ac (finiteBandPart_mem (fun _ : Unit => ρ) u)

/-- The finite positive transport supplied by an integral-preserving
L¹ isometry is a genuine band arrow, not merely a fixed-mass map.
Totalize outside the original principal band by its canonical
positive band projection. -/
def actualCarrierBandTransport (hInt : ∀ f, (∫ y, U f y ∂θ) = ∫ x, f x ∂ρ) : PositiveBandArrow (fun _ : Unit => ρ) (fun _ : Unit => θ) where
  map u := actualTransportedDensityLaw ρ θ U (finiteBandPart (fun _ : Unit => ρ) u)
  finite _ _ _ := inferInstance
  mem _ _ _ := singletonGeneratedBand_of_ac (actualTransportedDensityLaw_ac ρ θ U _)
  add u v := by
    intro _ _
    exact (finiteDecoder_congr (D := actualTransportedDensityLaw ρ θ U) _ _
      (finiteBandPart_add (fun _ : Unit => ρ) u v)).trans
        (actualTransportedDensityLaw_add ρ θ U
          (fun f hf => ((abs_preserving_of_integral_isometry ρ θ U hInt).1 f).mpr hf)
          _ _ (singletonBandPart_ac ρ u) (singletonBandPart_ac ρ v))
  smul c u := by
    intro _
    exact (finiteDecoder_congr (D := actualTransportedDensityLaw ρ θ U) _ _
      (finiteBandPart_smul_nnreal (fun _ : Unit => ρ) u c)).trans
        (actualTransportedDensityLaw_nnreal_smul ρ θ U
          (fun f hf => ((abs_preserving_of_integral_isometry ρ θ U hInt).1 f).mpr hf)
          c _ (singletonBandPart_ac ρ u))

theorem actualCarrierBandTransport_on_ac (u : Measure X) [IsFiniteMeasure u] (hu : u ≪ ρ) :
    (actualCarrierBandTransport ρ θ U hInt).map u = actualTransportedDensityLaw ρ θ U u := by
  have he : finiteBandPart (fun _ : Unit => ρ) u = u :=
    le_antisymm (finiteBandPart_le _ _)
      (finiteBandPart_greatest _ (singletonGeneratedBand_of_ac hu) le_rfl)
  change actualTransportedDensityLaw ρ θ U (finiteBandPart (fun _ : Unit => ρ) u) = _
  exact finiteDecoder_congr (D := actualTransportedDensityLaw ρ θ U) _ _ he

/-- No measurability of the raw Stone point into its whole Borel
sigma-field is needed. Corresponding physical cuts have the same
mass by their actual matching L¹ integrals. -/
theorem actualCarrierBandTransport_cut (u : Measure X) [IsFiniteMeasure u] (hu : u ≪ ρ)
    {C : Set X} {D : Set Y} (hC : MeasurableSet C) (hD : MeasurableSet D)
    (hCut : ∀ f, (∫ y in D, U f y ∂θ) = ∫ x in C, f x ∂ρ) :
    (actualCarrierBandTransport ρ θ U hInt).map u D = u C := by
  rw [actualCarrierBandTransport_on_ac ρ θ U hInt u hu]
  apply (measureReal_eq_measureReal_iff (measure_ne_top _ D) (measure_ne_top _ C)).mp
  have hPos := ((abs_preserving_of_integral_isometry ρ θ U hInt).1 _).mpr
    (trueDensityL1_nonneg ρ u)
  exact (measureOfL1_cut θ _ hPos hD).trans ((hCut _).trans (trueDensityL1_cut ρ u hu hC))

private theorem unchangedCarrier_signedVariation_real {V : Type*} [MeasurableSpace V]
    (a b : Measure V) [IsFiniteMeasure a] [IsFiniteMeasure b] :
    ((a.toSignedMeasure-b.toSignedMeasure).totalVariation univ).toReal =
      (a univ).toReal + (b univ).toReal - 2 * ((a⊓b) univ).toReal := by
  have ht := congrArg ENNReal.toReal (finite_signed_diff_TV_add_meet a b)
  have hm := measure_ne_top (a ⊓ b) univ
  rw [ENNReal.toReal_add (measure_ne_top _ _) (ENNReal.add_ne_top.mpr ⟨hm,hm⟩),
    ENNReal.toReal_add hm hm, ENNReal.toReal_add (measure_ne_top a _) (measure_ne_top b _)] at ht
  linarith only [ht]

theorem actualCarrierBandTransport_singular (u v : Measure X) [IsFiniteMeasure u]
    [IsFiniteMeasure v] (hu : u ≪ ρ) (hv : v ≪ ρ) (h : u ⟂ₘ v) :
    (actualCarrierBandTransport ρ θ U hInt).map u ⟂ₘ
      (actualCarrierBandTransport ρ θ U hInt).map v := by
  rw [actualCarrierBandTransport_on_ac ρ θ U hInt u hu,
    actualCarrierBandTransport_on_ac ρ θ U hInt v hv]
  let a := actualTransportedDensityLaw ρ θ U u
  let b := actualTransportedDensityLaw ρ θ U v
  have hPos : ∀ f, 0 ≤ f → 0 ≤ U f :=
    fun f hf => ((abs_preserving_of_integral_isometry ρ θ U hInt).1 f).mpr hf
  have ht := congrArg ENNReal.toReal (actualTransportedDensityLaw_TV ρ θ U hPos u v hu hv)
  change ((a.toSignedMeasure-b.toSignedMeasure).totalVariation univ).toReal = _ at ht
  rw [unchangedCarrier_signedVariation_real,unchangedCarrier_signedVariation_real] at ht
  have hmass (w : Measure X) [IsFiniteMeasure w] (hw : w ≪ ρ) :
      actualTransportedDensityLaw ρ θ U w univ = w univ := by
    have hc := actualCarrierBandTransport_cut ρ θ U hInt w hw
      MeasurableSet.univ MeasurableSet.univ (by simpa only [Measure.restrict_univ] using hInt)
    rwa [actualCarrierBandTransport_on_ac ρ θ U hInt w hw] at hc
  have ha : a univ = u univ := hmass u hu
  have hb : b univ = v univ := hmass v hv
  have hz : u⊓v = 0 := (Measure.mutuallySingular_iff_disjoint.mp h).eq_bot
  rw [ha,hb,hz] at ht
  simp only [show (0 : Measure X) univ = 0 from rfl,ENNReal.toReal_zero,mul_zero,sub_zero] at ht
  have h0 : ((a⊓b) univ).toReal = 0 := by linarith only [ht]
  have h0' : (a⊓b) univ = 0 := (ENNReal.toReal_eq_toReal_iff'
    (measure_ne_top (a⊓b) univ) ENNReal.zero_ne_top).mp (by simpa using h0)
  exact Measure.mutuallySingular_iff_disjoint.mpr
    (disjoint_iff.mpr (Measure.measure_univ_eq_zero.mp h0'))

#print axioms actualCarrierBandTransport_on_ac
#print axioms actualCarrierBandTransport_cut
#print axioms actualCarrierBandTransport_singular
end
end InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
