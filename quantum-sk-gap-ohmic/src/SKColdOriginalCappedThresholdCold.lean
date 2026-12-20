module

public import SKColdOriginalHighFieldCanonical
public import SKNativeOriginalStrictThresholdInterval

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped Classical ENNReal Topology
namespace SKCold

/-- Actual original canonical/cutoff/cold data at one rate, with no
replacement model. The two limits are ordered: the β→∞ circle
convergence is separate from the n→∞ limit of genuine finite cutoff
ground-mixture responses. -/
structure OriginalCappedColdAt {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ) : Prop where
  stages : ∀ j, Nonempty (PhysicalPicardSpectrum Γ (physicalFreeLineIter μ (j+1)).val)
  canonical : ∃ s : PhysicalPicardSpectrum Γ (physicalLineLeast μ).val,
    (s.law : Measure ℝ) {0}=0 ∧
    Transfer.Spectral (physicalLineLeast μ).val ∧
    Integrable (physicalLineLeast μ).val ∧
    Integrable (fun w=>2/w) (s.law : Measure ℝ) ∧
    lineMass (physicalLineLeast μ)=(∫ w,2/w ∂(s.law : Measure ℝ)) ∧
    lineMass (physicalLineLeast μ)≤1 ∧
    (∀ β>0, (∫ x,physicalCenteredCold prior hΓ β x)<1) ∧
    (∀ t,Tendsto (fun β : ℝ=>physicalCenteredCold prior hΓ β t)
      atTop (𝓝 ((physicalLineLeast μ).val t))) ∧
    Tendsto (fun β : ℝ=>∫ x,|physicalCenteredCold prior hΓ β x-
      (physicalLineLeast μ).val x|) atTop (𝓝 0) ∧
    (∀ t,Tendsto (fun n : ℕ=>
      (canonicalPicardExactFrame (s.law : Measure ℝ) Γ n).gibbsMixLag t)
        atTop (𝓝 ((physicalLineLeast μ).val t)))

/-- The least original physical line itself supplies the supersolution
needed by the previously checked spectral Picard construction. This
intermediate client uses its literal cap, not an unspecified comparison
bath. The marked Gibbs gate has already been discharged. -/
theorem original_capped_canonical_cold_at
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ : ℝ}
    (prior : RateP Γ μ) (hΓ : 1<Γ) (hCap : CappedPhysicalLine μ) :
    OriginalCappedColdAt prior (zero_lt_one.trans hΓ) := by
  let C := physicalLineLeast μ
  have hg := zero_lt_one.trans hΓ
  obtain ⟨hStages,s,h0,hSpec,hInt,hInv,hId,hM⟩ :=
    physicalCanonicalPicard_cone_cap_of_marked_fock prior hΓ C
      (physicalLineLeast_nonneg prior hg) hCap.1 hCap.2
      (fun t=>(physicalLineLeast_fixed prior hg t).le)
      (canonicalPicardMarkedGibbsGate_original prior hg)
  obtain ⟨hTherm,hCold,hL1⟩ :=
    original_one_site_cold_of_spectral_picard prior hΓ hSpec hInt hM
  refine ⟨hStages,⟨s,h0,hSpec,hInt,hInv,hId,hM,hTherm,hCold,hL1,?_⟩⟩
  intro t
  have hCut := original_cutoff_mixtures_tendsto_physical_line_update prior hg C s hInt
    (hM.trans_lt hΓ) (canonicalPicardExactFrame (s.law : Measure ℝ) Γ) t
  change Tendsto (fun n : ℕ=>
    (canonicalPicardExactFrame (s.law : Measure ℝ) Γ n).gibbsMixLag t)
      atTop (𝓝 ((physicalFreeLineUpdate μ (physicalLineLeast μ)).val t)) at hCut
  rw [physicalLineLeast_fixed prior hg t] at hCut
  exact hCut

/-- Actual entire original capped-interval client. In particular
the critical canonical line has mass exactly one, yet every finite
β remains strictly below one, including at the critical field.
Strictly above the endpoint, the actual cold mass is strictly
below one. The endpoint and interval are the already checked
literal original threshold, not an assumed abstract phase edge. -/
theorem original_capped_interval_canonical_cutoff_cold
    (μ : ℝ→Measure PathP) [∀ r, IsProbabilityMeasure (μ r)] (prior : RateFamily μ) :
    let g := PhysicalCapThreshold μ
    PhysicalCapRates μ=Ici g ∧ 1<strictLowerCanonicalRate ∧ strictLowerCanonicalRate<g ∧
    g<(19/10:ℝ) ∧ lineMass (physicalLineLeast (μ g))=1 ∧
    (∀ r>g,lineMass (physicalLineLeast (μ r))<1) ∧
    ∀ r≥g, ∃ h : 0<r, OriginalCappedColdAt (prior r h) h := by
  intro g
  obtain ⟨hRates,hq,hqg,hup,hEq,hAbove⟩ :=
    original_canonical_strict_threshold_interval μ prior
  refine ⟨hRates,hq,hqg,hup,hEq,hAbove,?_⟩
  intro r hr
  have hk : r∈PhysicalCapRates μ := by rw [hRates]; exact hr
  have hΓ : 1<r := (hq.trans hqg).trans_le hr
  exact ⟨hk.1,original_capped_canonical_cold_at (prior r hk.1) hΓ hk.2⟩

/-- At the actual physical critical endpoint, the canonical cold mass
saturates, but positive-temperature strictness is unchanged. -/
theorem original_critical_canonical_cutoff_cold
    (μ : ℝ→Measure PathP) [∀ r, IsProbabilityMeasure (μ r)] (prior : RateFamily μ) :
    let g := PhysicalCapThreshold μ
    ∃ h : 0<g, OriginalCappedColdAt (prior g h) h ∧ lineMass (physicalLineLeast (μ g))=1 := by
  intro g
  obtain ⟨_,_,_,_,hM,_,hAt⟩ := original_capped_interval_canonical_cutoff_cold μ prior
  obtain ⟨h,hData⟩ := hAt g le_rfl
  exact ⟨h,hData,hM⟩

/-- Strict deficiency of the actual canonical cold mass above the
original physical threshold, with the same cutoff and cold data. -/
theorem original_strict_capped_canonical_cutoff_cold
    (μ : ℝ→Measure PathP) [∀ r, IsProbabilityMeasure (μ r)] (prior : RateFamily μ)
    {r : ℝ} (hr : PhysicalCapThreshold μ<r) :
    ∃ h : 0<r, OriginalCappedColdAt (prior r h) h ∧ lineMass (physicalLineLeast (μ r))<1 := by
  obtain ⟨_,_,_,_,_,hM,hAt⟩ := original_capped_interval_canonical_cutoff_cold μ prior
  obtain ⟨h,hData⟩ := hAt r hr.le
  exact ⟨h,hData,hM r hr⟩

end SKCold
#print axioms SKCold.original_capped_canonical_cold_at
#print axioms SKCold.original_capped_interval_canonical_cutoff_cold
#print axioms SKCold.original_critical_canonical_cutoff_cold
#print axioms SKCold.original_strict_capped_canonical_cutoff_cold
