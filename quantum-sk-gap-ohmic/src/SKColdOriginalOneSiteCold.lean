module
public import SKColdPhysicalLinePositive
public import SKColdContainingReferenceCover

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked SKCold.Winding
open scoped Classical
namespace SKCold

theorem originalWeightedCover_of_canonical_regularity {μ : Measure PathP}
    [IsProbabilityMeasure μ] {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ)
    {C : ColdIterBath} (hC : Continuous C.val) (hI : Integrable C.val)
    (he : Function.Even C.val) (hn : ∀ t,0≤C.val t) (hm : AntitoneOn C.val (Ici (0:ℝ)))
    (hMass : (∫ x,C.val x)<Γ) :
    OriginalWeightedContinuumCover (μ:=μ) C := by
  intro β hβ t ht
  exact actual_fixed_period_cover_into_free_line prior hΓ hβ C hC hI he hn hm hMass
    (by simpa only [neg_div] using ht)

/-- The actual original one-site R102 physical finite-circle and cold
covariance conclusions follow from the canonical line construction's
already scoped properties. No finite or continuum current comparison
and no cold transfer is left as a hypothesis.

This is not the selected many-spin SK diagonal theorem. The variable
C is the cold canonical law, supplied with its exact free-line equation
and least-fixed property, continuity, evenness, monotonicity and mass.
All subsequent one-site amplitudes and finite/cold limits use the
literal original zero-field telegraph path law. -/
theorem original_one_site_cold_of_least_canonical {μ : Measure PathP}
    [IsProbabilityMeasure μ] {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 1<Γ)
    {C : ColdIterBath} (hC : Continuous C.val) (hI : Integrable C.val)
    (he : Function.Even C.val) (hn : ∀ t,0≤C.val t) (hm : AntitoneOn C.val (Ici (0:ℝ)))
    (hMass : (∫ x,C.val x)≤1)
    (hFix : ∀ t,(physicalFreeLineUpdate μ C).val t=C.val t)
    (hLeast : ∀ D : ColdIterBath,(∀ t,0≤D.val t) →
      (∀ t,(physicalFreeLineUpdate μ D).val t=D.val t) → ∀ t,C.val t≤D.val t) :
    (∀ β>0, (∫ x,physicalCenteredCold prior (zero_lt_one.trans hΓ) β x)<1) ∧
    (∀ t,Tendsto (fun β : ℝ => physicalCenteredCold prior (zero_lt_one.trans hΓ) β t) atTop (𝓝 (C.val t))) ∧
    Tendsto (fun β : ℝ => ∫ x,|physicalCenteredCold prior (zero_lt_one.trans hΓ) β x-C.val x|)
      atTop (𝓝 0) := by
  have hΓ0 : 0<Γ := zero_lt_one.trans hΓ
  have hRaw := originalWeightedCover_of_canonical_regularity prior hΓ0 hC hI he hn hm (hMass.trans_lt hΓ)
  have input := originalColdSqueezeInputs_of_weightedCover prior hΓ0 hC hI he hn hm hFix hLeast hRaw
  refine ⟨?_,physicalCenteredCold_tendsto prior hΓ0 input hI he hn hm,
    physicalCenteredCold_L1 prior hΓ0 input C.property.1 hI he hn hm⟩
  intro β hβ
  exact (physicalCenteredCold_strict_mass_of_weightedCover prior hΓ0 hβ hC hI he hn hm hFix hRaw).trans_le hMass

end SKCold
end
#print axioms SKCold.originalWeightedCover_of_canonical_regularity
#print axioms SKCold.original_one_site_cold_of_least_canonical
