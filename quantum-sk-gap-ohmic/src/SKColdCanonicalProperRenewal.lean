module

public import SKColdOriginalCappedThresholdCold
public import SKNativePhysicalDeficitOriginal

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped Classical ENNReal Topology
namespace SKCold

theorem original_canonical_self_axis
    {Γ : ℝ} {C : ℝ → ℝ} (s : PhysicalPicardSpectrum Γ C) (hI : Integrable C)
    (x : ℝ) :
    SKFock.selfBathAxis (s.law : Measure ℝ) (x^2) = Transfer.mc (Transfer.dm C) x := by
  have hp := s.positive_of_integrable hI
  have hL : Passive.line (s.law : Measure ℝ) = C := (funext s.lag).symm
  have hS := s.toSpectral hI
  obtain ⟨hMeas,hNonneg⟩ := Transfer.spectral_basic hS
  have hFourier := (Transfer.spectral_integral hp (hL.symm ▸ hI)).2.2 x
  rw [hL] at hFourier
  rw [Transfer.mc,Transfer.dm_int hMeas hNonneg]
  exact hFourier.symm

/-- Exact original canonical positive proper renewal, obtained by constructing
the positive proper measure from the actual finite oscillator Gibbs mixtures.
This is not a weighted proper-row estimate or a gap assertion. -/
theorem original_capped_physical_proper_renewal
    {m : Measure PathP} [IsProbabilityMeasure m] {Γ : ℝ}
    (prior : RateP Γ m) (hΓ : 1<Γ) (hc : CappedPhysicalLine m) :
    let C := (physicalLineLeast m).val
    ∃ s : PhysicalPicardSpectrum Γ C, ∃ σ : Measure ℝ,
      IsFiniteMeasure σ ∧ (∀ᵐ w ∂σ, 0<w) ∧
      (forall z : ℝ, 0≤z →
        let S := SKFock.selfBathAxis (s.law : Measure ℝ) z
        (∫ w,w^2/(w^2+z) ∂σ)=S/(1+S^2)) ∧
      Transfer.Removal (fun _ : Unit => C) C (fun _ => σ) ∧
      Transfer.dm C = Transfer.proper σ + Transfer.proper σ ∗
        (Transfer.dm C ∗ Transfer.dm C) := by
  intro C
  obtain ⟨s,_,_,σ,hσ,hpos,haxis⟩ := original_capped_line_stieltjes_second_third prior hΓ hc
  let _ : IsFiniteMeasure σ := hσ
  have hI : Integrable C := hc.1
  have hSpectral : Transfer.Spectral C := s.toSpectral hI
  obtain ⟨hMeas,hNonneg⟩ := Transfer.spectral_basic hSpectral
  have hEq (x : ℝ) : Transfer.stieltjes σ x = (Transfer.mc (Transfer.dm C) x) /
      (1+Transfer.mc (Transfer.dm C) x*Transfer.mc (Transfer.dm C) x) := by
    have he := haxis (x^2) (sq_nonneg x)
    dsimp only at he
    rw [original_canonical_self_axis s hI x] at he
    simpa only [Transfer.stieltjes,pow_two] using he
  exact ⟨s,σ,hσ,hpos,haxis,fun _=>⟨hpos,hEq⟩,
    Transfer.renew_from_removal hSpectral hSpectral hMeas hI hNonneg
      hMeas hI hNonneg hpos hEq⟩

/-- Exact critical square branch, before any use of a finite second
proper moment or a Tauberian theorem. The scalar defect has no fitted
scale or stationary bias; its axis is that of the same canonical law. -/
theorem original_critical_proper_axis_square
    {m : Measure PathP} [IsProbabilityMeasure m] {Γ : ℝ}
    (prior : RateP Γ m) (hΓ : 1<Γ) (hc : CappedPhysicalLine m)
    (hcrit : lineMass (physicalLineLeast m) = 1) :
    ∃ s : PhysicalPicardSpectrum Γ (physicalLineLeast m).val, ∃ σ : Measure ℝ,
      IsFiniteMeasure σ ∧ (∀ᵐ w ∂σ, 0<w) ∧ Transfer.stieltjes σ 0 = 1/2 ∧
      ∀ x : ℝ, 0<x →
        let S := Passive.axis (s.law : Measure ℝ) x
        0<S ∧ (Transfer.stieltjes σ x)⁻¹ - 2 = (1-S)^2/S := by
  obtain ⟨s,σ,hσ,hpos,_,hrem,_⟩ := original_capped_physical_proper_renewal prior hΓ hc
  have hi := hc.1
  have hC := s.toSpectral hi
  obtain ⟨hMeas,hNonneg⟩ := Transfer.spectral_basic hC
  refine ⟨s,σ,hσ,hpos,?_,?_⟩
  · have hm : Transfer.mc (Transfer.dm (physicalLineLeast m).val) 0 = 1 := by
      rw [Transfer.mc,Transfer.dm_int hMeas hNonneg]
      simpa [lineMass] using hcrit
    rw [(hrem ()).2 0,hm]
    norm_num
  · intro x _
    dsimp only
    have hp := s.positive_of_integrable hi
    have hI := (s.susceptibility hi).1
    have hS : 0<Passive.axis (s.law : Measure ℝ) x := by
      let v := (s.law : Measure ℝ)
      have hm : v ≠ 0 := by
        intro h
        have hOne : v univ = 1 := measure_univ
        simp [h] at hOne
      have hin := Passive.axis_int ⟨hp,hm⟩ hI x
      refine (integral_pos_iff_support_of_nonneg_ae ?_ hin).mpr ?_
      · filter_upwards [hp] with w hw
        positivity
      · refine (show 0<v univ by simp [v]).trans_le (measure_mono_ae ?_)
        filter_upwards [hp] with w hw
        exact fun _=> ne_of_gt (by positivity : 0<2*w/(w^2+x^2))
    refine ⟨hS,?_⟩
    rw [(hrem ()).2 x,←original_canonical_self_axis s hi x]
    change ((Passive.axis (s.law : Measure ℝ) x) /
      (1+Passive.axis (s.law : Measure ℝ) x*Passive.axis (s.law : Measure ℝ) x))⁻¹ - 2 = _
    have hn : 1+Passive.axis (s.law : Measure ℝ) x*Passive.axis (s.law : Measure ℝ) x ≠ 0 := by positivity
    field_simp [hS.ne',hn]; ring

end SKCold
#print axioms SKCold.original_canonical_self_axis
#print axioms SKCold.original_capped_physical_proper_renewal
#print axioms SKCold.original_critical_proper_axis_square
