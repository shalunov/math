module

public import SKNativeColdEndpointIdentification
public import SKColdOriginalCappedThresholdCold
public import SKColdOriginalCanonicalResolved
public import SKStrongSelection
public import SKQuenchedCoupling

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Set Marked
open scoped Classical ENNReal Topology

namespace SK

/-- An identified physical lag is already enough to identify the original
unit-clock Hilbert--Schmidt center; no second selection assumption is needed. -/
theorem fixed_lag_original_strong_block {Γ β : ℝ} {hg : 0≤Γ} {hb : 0<β}
    {c : ℝ→ℝ} (hc : FixedLag hg hb c) :
    ∃ K : Kern, (fun y : ℝ×ℝ=>c |β*y.1-β*y.2|) =ᵐ[clock2] K ∧
      Tendsto (meanSquareBlock Γ β K) atTop (𝓝 0) := by
  obtain ⟨ρ,hr,_⟩ := grid_compact hg hb id tendsto_id
  obtain ⟨z,hz,he⟩ := ((grid_good hr).and (hc ρ hr)).exists
  have hm : MemLp (unitProfile Γ hb z) 2 clock2 := MemLp.of_bound
    (unit_cont hg hb z).aestronglyMeasurable 1 (by
      filter_upwards [unit_bound hg hz] with y hy
      simpa only [Real.norm_eq_abs] using hy)
  let K : Kern := hm.toLp _
  have hK : unitProfile Γ hb z =ᵐ[clock2] K := hm.coeFn_toLp.symm
  have hzn : unitProfile Γ hb z =ᵐ[clock2] (fun y : ℝ×ℝ=>c |β*y.1-β*y.2|) :=
    ae_clock.mono fun y hy=>he (time_gap (clock_duration hb hy.1) (clock_duration hb hy.2))
  have hPhys : PhysicalCenter hg hb K := by
    intro m hl
    filter_upwards [hc m hl] with w hw
    have hww : unitProfile Γ hb w =ᵐ[clock2] (fun y : ℝ×ℝ=>c |β*y.1-β*y.2|) :=
      ae_clock.mono fun y hy=>hw (time_gap (clock_duration hb hy.1) (clock_duration hb hy.2))
    exact hww.trans (hzn.symm.trans hK)
  exact ⟨K,hzn.symm.trans hK,strong_center hPhys⟩

/-- Strict fixed-temperature physical support and cold conclusions on one
and the same spectral law. The named warm hypothesis is an assertion
about genuinely unmarked original SK, not an impurity trial law. -/
structure OriginalSelectedWarmGate {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ) : Prop where
  fixed : ∀ β : ℝ, ∀ hb : 0<β, FixedLag hΓ.le hb (SKCold.physicalCircleDepthSup prior hΓ β)
  pair : ∀ β : ℝ, 0<β → Tendsto (pairMoment Γ β 1) atTop (𝓝 0)

/-- For each fixed positive β use the literal original sample laws.
The weak cold limit is taken only after the fixed-β volume limits. -/
structure OriginalSelectedSpectrumAt {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ) (ν : SpectrumP) : Prop where
  nonnegative : NonnegFreq ν
  no_elastic : (ν : Measure ℝ) {0}=0
  laplace : ∀ t≥0,(SKCold.physicalLineLeast μ).val t=coldLaplaceLag ν t
  ward : wardMass ν≤ENNReal.ofReal (4*Γ^2)
  fixed_temperature : ∃ u : ℝ→SpectrumP,
    (∀ β : ℝ, ∀ hb : 0<β,
      SpectralLimit β (SKCold.physicalCircleDepthSup prior hΓ β) (u β) ∧
      wardMass (u β)≤ENNReal.ofReal (4*Γ^2) ∧
      WeakInProb (fun n : ℕ=>bondLaw (n+1)) (fun n=>bondSpectrum (Nat.succ_pos n) Γ β) (u β) ∧
      WeakInProb (fun n : ℕ=>disorder (n+1))
        (fun n=>orderedSpectrum (Nat.succ_pos n) Γ β) (u β) ∧
      Tendsto (fun n : ℕ=>meanSpectrum (Nat.succ_pos n) Γ hb) atTop (𝓝 (u β))) ∧
    Tendsto u atTop (𝓝 ν)
  block : ∀ β : ℝ, 0<β → ∃ K : Kern,
    (fun y : ℝ×ℝ=>SKCold.physicalCircleDepthSup prior hΓ β |β*y.1-β*y.2|) =ᵐ[clock2] K ∧
    Tendsto (meanSquareBlock Γ β K) atTop (𝓝 0)
  pair : ∀ β : ℝ, 0<β → Tendsto (pairMoment Γ β 1) atTop (𝓝 0)

open SKCold in
/-- The actual measured law from the original many-spin system is literally
the canonical law whose edge and resolved critical conclusions are proved.
The selection gate is the only hypothesis from greater-than-one-site physics. -/
theorem original_selected_same_canonical_resolved_at
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ : ℝ}
    (prior : RateP Γ μ) (hΓ : 1<Γ) (hcap : CappedPhysicalLine μ)
    (hselect : OriginalSelectedWarmGate prior (zero_lt_one.trans hΓ)) :
    ∃ s : PhysicalPicardSpectrum Γ (physicalLineLeast μ).val, ∃ σ : Measure ℝ,
      IsFiniteMeasure σ ∧ (∀ᵐ w ∂σ,0<w) ∧
      OriginalSelectedSpectrumAt prior (zero_lt_one.trans hΓ) s.law ∧
      (∀ β>0, (∫ t,physicalCenteredCold prior (zero_lt_one.trans hΓ) β t)<1) ∧
      Tendsto (fun β : ℝ=>∫ t,|physicalCenteredCold prior (zero_lt_one.trans hΓ) β t-
        (physicalLineLeast μ).val t|) atTop (𝓝 0) ∧
      CanonicalGapIntegratedAt s σ ∧
      (s.law : Measure ℝ) ≤ ENNReal.ofReal (1/Real.pi) • (volume : Measure ℝ) ∧
      (s.law : Measure ℝ) ≪ volume ∧
      (lineMass (physicalLineLeast μ)=1 →
        OhmicDensityLocalL1 (s.law : Measure ℝ) (Real.sqrt (Transfer.slope (Transfer.proper σ)))) := by
  obtain ⟨_,_,hSpec,hInt,_,_,hMass,hCircle,_,hL1,_⟩ :=
    (original_capped_canonical_cold_at prior hΓ hcap).canonical
  obtain ⟨ν,hν,h0,hLag,hWard,u,hU,hCold⟩ :=
    original_selected_r102_to_cold prior hΓ hSpec hInt hMass hselect.fixed
  obtain ⟨s,σ,hσ,hσPos,_,d⟩ := original_capped_canonical_gap_integrated prior hΓ hcap
  let _ : IsFiniteMeasure σ := hσ
  have heq : ν=s.law := cold_actual_measure_same_as_source hν s.nonneg hLag (funext s.lag)
  subst ν
  obtain ⟨hdom,hac,hresolved⟩ := original_canonical_density_of_physical_integrated s σ d
  refine ⟨s,σ,hσ,hσPos,
    ⟨hν,h0,hLag,hWard,⟨u,?_,hCold⟩,fun β hb=>fixed_lag_original_strong_block (hselect.fixed β hb),hselect.pair⟩,
    hCircle,hL1,d,hdom,hac,hresolved⟩
  intro β hb
  obtain ⟨ha,hbnd,ho,hm⟩ := hU β hb
  exact ⟨ha,mean_ward_limit (fun n=>Nat.succ_pos n) hm,hbnd,ho,hm⟩

end SK

#print axioms SK.fixed_lag_original_strong_block
#print axioms SK.original_selected_same_canonical_resolved_at
