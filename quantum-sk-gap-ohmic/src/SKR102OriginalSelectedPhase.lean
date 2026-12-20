module

public import SKR102OriginalSelectedPhysicalEndpoint
public import SKNativeOriginalFifthEndToEnd

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Set Marked
open scoped Classical ENNReal Topology

namespace SK
open SKCold

/-- The sharp canonical rate is not an assumed phase boundary in this
conditional original many-spin transfer. The spectral law is the same
one as in the ordered volume-then-cold limit. At the boundary the
integrated and resolved statements use exactly the same original
proper-kernel coefficient. -/
theorem original_selected_phase_from_fixed_temperature
    (μ : ℝ→Measure PathP) [∀ r,IsProbabilityMeasure (μ r)] (prior : RateFamily μ)
    {Γ : ℝ} (hΓ : 0<Γ) (hAbove : PhysicalCapThreshold μ≤Γ)
    (hSelect : OriginalSelectedWarmGate (prior Γ hΓ) hΓ) :
    (150069/100000:ℝ) < PhysicalCapThreshold μ ∧ PhysicalCapThreshold μ < (19/10:ℝ) ∧
    ∃ s : PhysicalPicardSpectrum Γ (physicalLineLeast (μ Γ)).val, ∃ σ : Measure ℝ,
      IsFiniteMeasure σ ∧ (∀ᵐ w ∂σ,0<w) ∧
      OriginalSelectedSpectrumAt (prior Γ hΓ) hΓ s.law ∧
      (∀ β>0, (∫ t,physicalCenteredCold (prior Γ hΓ) hΓ β t)<1) ∧
      Tendsto (fun β : ℝ=>∫ t,|physicalCenteredCold (prior Γ hΓ) hΓ β t-
        (physicalLineLeast (μ Γ)).val t|) atTop (𝓝 0) ∧
      (s.law : Measure ℝ) ≤ ENNReal.ofReal (1/Real.pi) • (volume : Measure ℝ) ∧
      (s.law : Measure ℝ) ≪ volume ∧
      (PhysicalCapThreshold μ<Γ →
        ∃ a>0, (s.law : Measure ℝ).support ⊆ Ici a ∧ Passive.ExpMoment (s.law : Measure ℝ)) ∧
      (Γ=PhysicalCapThreshold μ →
        let P := Transfer.proper σ
        let B := Real.sqrt (Transfer.slope P)
        Transfer.HasMoment 2 P ∧ Transfer.HasMoment (5/2) P ∧
        0<B ∧ B^2=2*(∫ t,t^2 ∂P) ∧
        Tendsto (fun x=>(1-Passive.axis (s.law : Measure ℝ) x)/x) (𝓝[>] 0) (𝓝 B) ∧
        Tendsto (fun x=>(s.law : Measure ℝ).real (Ioc 0 x)/x^2) (𝓝[>] 0) (𝓝 (B/(2*Real.pi))) ∧
        Tendsto (fun t=>t^2*(physicalLineLeast (μ Γ)).val t) atTop (𝓝 (B/Real.pi)) ∧
        OhmicDensityLocalL1 (s.law : Measure ℝ) B) := by
  obtain ⟨hRates,hlo,hup,hAt,hStrict⟩ := original_canonical_sharp_threshold_complete μ prior
  have hLower : (150069/100000:ℝ) < PhysicalCapThreshold μ := hlo
  have hOne : 1<Γ := (by norm_num : (1:ℝ)<150069/100000).trans (hLower.trans_le hAbove)
  have hCapRate : Γ∈PhysicalCapRates μ := by rw [hRates]; exact hAbove
  have hcap : CappedPhysicalLine (μ Γ) := hCapRate.2
  obtain ⟨s,σ,hσ,hpositive,hphysical,hcircle,hL1,d,hdom,hac,hresolved⟩ :=
    original_selected_same_canonical_resolved_at (prior Γ hΓ) hOne hcap hSelect
  refine ⟨hLower,hup,s,σ,hσ,hpositive,hphysical,hcircle,hL1,hdom,hac,?_,?_⟩
  · intro hΓs
    obtain ⟨⟨a,ha,hgap⟩,hExp⟩ := d.strictly_stable (hStrict Γ hΓs)
    refine ⟨a,ha,Measure.support_subset_of_isClosed isClosed_Ici ?_,hExp⟩
    filter_upwards [s.positive_of_integrable hcap.1,measure_eq_zero_iff_ae_notMem.mp hgap] with w hp hn
    exact le_of_not_gt fun hw=>hn ⟨hp,hw⟩
  · intro he
    have hMass : lineMass (physicalLineLeast (μ Γ))=1 := he ▸ hAt
    obtain ⟨h2,h52,hB,hcoef,haxis,hcum,hlap⟩ := d.critical hMass
    exact ⟨h2,h52,hB,hcoef,haxis,hcum,hlap,hresolved hMass⟩

end SK

#print axioms SK.original_selected_phase_from_fixed_temperature
