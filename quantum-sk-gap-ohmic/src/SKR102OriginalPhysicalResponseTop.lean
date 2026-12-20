module

public import SKR102OriginalSelectedPhase
public import SKR102OriginalExactWarmGate
public import SKR102OriginalPhysicalUniform

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Set Marked
open scoped Classical ENNReal Topology

namespace SK
open SKCold

/-- The single original-model selection interface for the R102 Ch. 4/6
stable and critical response. Each fixed positive inverse temperature
supplies one common, genuinely unmarked center for the base contact,
actual left amplitude, and positive-probe right secants. None of the
fields may be supplied by an unrelated trial optimizer. It is an
explicit hypothesis of the original many-spin response theorem below. -/
structure OriginalR102PhysicalSignedStepSelection
    (μ : ℝ→Measure PathP) [∀ r,IsProbabilityMeasure (μ r)]
    (prior : RateFamily μ) (Γ : ℝ) : Prop where
  same_center : ∀ hΓ : 0<Γ, ∀ β : ℝ, ∀ hb : 0<β, ∃ D : Kern,
    (fun y : ℝ×ℝ=>physicalCircleDepthSup (prior Γ hΓ) hΓ β |β*y.1-β*y.2|) =ᵐ[clock2] D ∧
    D∈optimizerSet β (physicalF Γ β) 0 ∧
    ringFree Γ β (ringField β 1 D)≤physicalF Γ β (ringField β 1 D) ∧
    ActualLeftFieldQuadratic Γ β D ∧ SecantUpper Γ hb D

/-- All conclusions refer to the same original physical local law
`s.law`, with the literal zero-bias canonical one-site input and proper
measure `σ`. The selected-spectra field encodes the thermodynamic limit
for the true sample measure at each fixed β before the weak cold limit. -/
structure OriginalR102PhysicalResponseAt
    (μ : ℝ→Measure PathP) [∀ r,IsProbabilityMeasure (μ r)]
    (prior : RateFamily μ) {Γ : ℝ} (hΓ : 0<Γ)
    (s : PhysicalPicardSpectrum Γ (physicalLineLeast (μ Γ)).val) (σ : Measure ℝ) : Prop where
  proper_finite : IsFiniteMeasure σ
  proper_positive : ∀ᵐ w ∂σ,0<w
  canonical_line_spectral : Transfer.Spectral (physicalLineLeast (μ Γ)).val
  canonical_line_integrable : Integrable (physicalLineLeast (μ Γ)).val
  canonical_line_cap : lineMass (physicalLineLeast (μ Γ))≤1
  literal_least_circle : ∀ β : ℝ, ∀ hb : 0<β,
    physicalCircleDepthSup (prior Γ hΓ) hΓ β = (physicalCircleLeast (prior Γ hΓ) hΓ hb).val
  circle_fixed : ∀ β : ℝ, ∀ hb : 0<β, ∀ t,
    (physicalCircleUpdate (prior Γ hΓ) hΓ hb (physicalCircleLeast (prior Γ hΓ) hΓ hb)).val t =
      (physicalCircleLeast (prior Γ hΓ) hΓ hb).val t
  circle_minimal : ∀ β : ℝ, ∀ hb : 0<β, ∀ K : ColdIterBath, (∀ t,0≤K.val t) →
    (∀ t,(physicalCircleUpdate (prior Γ hΓ) hΓ hb K).val t≤K.val t) →
    ∀ t,(physicalCircleLeast (prior Γ hΓ) hΓ hb).val t≤K.val t
  circle_normal : ∀ β : ℝ, 0<β → NormalLag β (physicalCircleDepthSup (prior Γ hΓ) hΓ β)
  circle_strict_ordinary : ∀ β : ℝ, 0<β →
    (∫ t in (0:ℝ)..β,physicalCircleDepthSup (prior Γ hΓ) hΓ β t)<1
  actual_uniform : ∀ β : ℝ, 0<β → ∀ ε : ℝ, 0<ε →
    SmallEvent (fun n=>annealed n Γ β) (fun n=>{p : History n |
      ∃ u∈Icc (0:ℝ) β,∃ v∈Icc (0:ℝ) β,
        ε < |Q p u v-physicalCircleDepthSup (prior Γ hΓ) hΓ β (|u-v|)|})
  actual_selected_spectra : OriginalSelectedSpectrumAt (prior Γ hΓ) hΓ s.law
  cold_pointwise : ∀ t,Tendsto (fun β : ℝ=>physicalCenteredCold (prior Γ hΓ) hΓ β t)
    atTop (𝓝 ((physicalLineLeast (μ Γ)).val t))
  cold_L1 : Tendsto (fun β : ℝ=>∫ t,|physicalCenteredCold (prior Γ hΓ) hΓ β t-
    (physicalLineLeast (μ Γ)).val t|) atTop (𝓝 0)
  density_bound : (s.law : Measure ℝ) ≤ ENNReal.ofReal (1/Real.pi) • (volume : Measure ℝ)
  absolutely_continuous : (s.law : Measure ℝ) ≪ volume
  strictly_stable : PhysicalCapThreshold μ<Γ →
    lineMass (physicalLineLeast (μ Γ))<1 ∧
    ∃ a>0,(s.law : Measure ℝ).support ⊆ Ici a ∧ Passive.ExpMoment (s.law : Measure ℝ)
  critical : Γ=PhysicalCapThreshold μ →
    let P := Transfer.proper σ
    let B := Real.sqrt (Transfer.slope P)
    lineMass (physicalLineLeast (μ Γ))=1 ∧
    Transfer.HasMoment 2 P ∧ Transfer.HasMoment (5/2) P ∧
    0<B ∧ B^2=2*(∫ t,t^2 ∂P) ∧
    Tendsto (fun x=>(1-Passive.axis (s.law : Measure ℝ) x)/x) (𝓝[>] 0) (𝓝 B) ∧
    Tendsto (fun x=>(s.law : Measure ℝ).real (Ioc 0 x)/x^2) (𝓝[>] 0) (𝓝 (B/(2*Real.pi))) ∧
    Tendsto (fun t=>t^2*(physicalLineLeast (μ Γ)).val t) atTop (𝓝 (B/Real.pi)) ∧
    OhmicDensityLocalL1 (s.law : Measure ℝ) B

/-- R102 original stable and critical SK: exact downstream consumer of
its one real fixed-temperature signed-step selection interface. Uniform
physical pin convergence (and hence the printed lag topology), unit-clock
HS convergence, replica vanishing, both Ward caps, and the true sampled
folded spectra all precede the weak cold limit at the fixed original
field. At criticality the integrated (1/t^2) law and resolved local
L¹ density use the same proper coefficient on the same limiting local
measure. This is not a statement of pointwise density convergence, a
global Hamiltonian gap, a ground-first/joint limit, or broken-side selection. -/
theorem original_r102_physical_response_of_signed_steps
    (μ : ℝ→Measure PathP) [∀ r,IsProbabilityMeasure (μ r)] (prior : RateFamily μ)
    {Γ : ℝ} (hRate : PhysicalCapThreshold μ≤Γ)
    (hSelection : OriginalR102PhysicalSignedStepSelection μ prior Γ) :
    PhysicalCapRates μ=Ici (PhysicalCapThreshold μ) ∧
    (150069/100000:ℝ)<PhysicalCapThreshold μ ∧ PhysicalCapThreshold μ<(19/10:ℝ) ∧
    ∃ hΓ : 0<Γ, ∃ s : PhysicalPicardSpectrum Γ (physicalLineLeast (μ Γ)).val,
      ∃ σ : Measure ℝ, OriginalR102PhysicalResponseAt μ prior hΓ s σ := by
  obtain ⟨hRates,hlo,hup,hAt,hStrict⟩ := original_canonical_sharp_threshold_complete μ prior
  have h1 : 1<Γ := (by norm_num : (1:ℝ)<150069/100000).trans (hlo.trans_le hRate)
  let hΓ : 0<Γ := zero_lt_one.trans h1
  have hcRate : Γ∈PhysicalCapRates μ := by rw [hRates]; exact hRate
  have hCap : CappedPhysicalLine (μ Γ) := hcRate.2
  have hWarm : OriginalSelectedWarmGate (prior Γ hΓ) hΓ :=
    original_selected_warm_gate_of_signed_step (prior Γ hΓ) hΓ (hSelection.same_center hΓ)
  obtain ⟨_,_,s,σ,hσ,hσPos,hActual,hStrictCircle,hColdL1,hDom,hAc,hGap,hCritical⟩ :=
    original_selected_phase_from_fixed_temperature μ prior hΓ hRate hWarm
  obtain ⟨_,_,hSpec,hI,_,_,hMass,_,hCold,_,_⟩ :=
    (original_capped_canonical_cold_at (prior Γ hΓ) h1 hCap).canonical
  refine ⟨hRates,hlo,hup,hΓ,s,σ,{
    proper_finite := hσ
    proper_positive := hσPos
    canonical_line_spectral := hSpec
    canonical_line_integrable := hI
    canonical_line_cap := hMass
    literal_least_circle := ?_
    circle_fixed := fun _ hb t=>physicalCircleLeast_fixed (prior Γ hΓ) hΓ hb t
    circle_minimal := fun _ hb _ hK hS t=>physicalCircleLeast_le_super (prior Γ hΓ) hΓ hb hK hS t
    circle_normal := fun _ hb=>original_canonical_circle_normal_lag (prior Γ hΓ) hΓ hb
    circle_strict_ordinary := ?_
    actual_uniform := ?_
    actual_selected_spectra := hActual
    cold_pointwise := hCold
    cold_L1 := hColdL1
    density_bound := hDom
    absolutely_continuous := hAc
    strictly_stable := fun h=>⟨hStrict Γ h,hGap h⟩
    critical := fun he=>⟨he ▸ hAt,hCritical he⟩
  }⟩
  · intro β hb
    funext t
    simp only [physicalCircleDepthSup,physicalCircleIterAt,dif_pos hb,physicalCircleLeast,depthSupBath]
  · intro β hb
    rw [original_canonical_circle_ordinary_mass (prior Γ hΓ) hΓ hb]
    exact hStrictCircle β hb
  · intro β hb ε hε
    exact fixed_lag_original_physical_uniform (hWarm.fixed β hb) hε

end SK

#print axioms SK.original_r102_physical_response_of_signed_steps
