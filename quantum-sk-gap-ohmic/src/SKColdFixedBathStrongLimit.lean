module
public import SKColdFixedBathCircleMass

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped ENNReal Classical
namespace SKCold
open Winding Current

def centeredFixedBathResponse (μ : Measure PathP) (β : ℝ) (K : ℝ → ℝ) (t : ℝ) : ℝ :=
  (centeredPeriod β).indicator (physicalCyclicResponse μ β K) t

private theorem not_centeredPeriod_of_nonpos {β : ℝ} (hβ : β≤0) (t : ℝ) :
    t∉centeredPeriod β := by
  intro ht
  have h1 := ht.1
  have h2 := ht.2
  linarith

theorem fixedBathCenteredResponse_meas {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ β : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ)
    {K : ℝ→ℝ} (hC : Continuous K) (hI : Integrable K) (he : Function.Even K)
    (hp : ∀ t,0≤K t) (hm : AntitoneOn K (Ici (0:ℝ))) :
    Measurable (centeredFixedBathResponse μ β K) := by
  by_cases hb : 0<β
  · let _ : IsProbabilityMeasure (physicalLoopPrior μ β) := physicalLoopPrior_probability prior hΓ hb
    have hM := (periodizedBath_continuous hb hC hI he hp hm).measurable
    have hh : Measurable (physicalCyclicResponse μ β K) := freePairResponse_meas (μ:=physicalLoopPrior μ β) (β/2) 0 hM
    exact hh.indicator measurableSet_Ico
  · have heq : centeredFixedBathResponse μ β K=(fun _ => 0) := by
      funext t
      exact indicator_of_notMem (not_centeredPeriod_of_nonpos (le_of_not_gt hb) t) _
    rw [heq]
    exact measurable_const

theorem fixedBathCenteredResponse_nonneg {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ β : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ)
    {K : ℝ→ℝ} (hC : Continuous K) (hI : Integrable K) (he : Function.Even K)
    (hp : ∀ t,0≤K t) (hm : AntitoneOn K (Ici (0:ℝ))) (t : ℝ) :
    0≤centeredFixedBathResponse μ β K t := by
  by_cases ht : t∈centeredPeriod β
  · have hβ : 0<β := lt_of_not_ge (fun h => not_centeredPeriod_of_nonpos h t ht)
    obtain ⟨B,hB,hKb⟩ := periodizedBath_uniform_bounded hβ hI he hp hm
    have hM := (periodizedBath_continuous hβ hC hI he hp hm).measurable
    have hh0 : (0:ℝ)∈Icc (-(β/2)) (β/2) := ⟨by linarith,by linarith⟩
    rw [centeredFixedBathResponse,indicator_of_mem ht]
    exact physicalLoopWindow_pair_nonneg μ prior hΓ hβ hh0 ⟨ht.1,ht.2.le⟩ hM hB hKb
      (fun u=>tsum_nonneg (fun _=>hp _))
  · simp only [centeredFixedBathResponse,indicator_of_notMem ht,le_refl]

theorem fixedBathCenteredResponse_lintegral {μ : Measure PathP} [IsProbabilityMeasure μ]
    (β : ℝ) (K : ℝ→ℝ) :
    (∫⁻ t,ENNReal.ofReal (centeredFixedBathResponse μ β K t)) =
      ∫⁻ t in centeredPeriod β,ENNReal.ofReal (physicalCyclicResponse μ β K t) := by
  rw [←lintegral_indicator (s:=centeredPeriod β) measurableSet_Ico]
  apply congrArg (lintegral volume)
  funext t
  by_cases ht : t∈centeredPeriod β
  · simp only [centeredFixedBathResponse,indicator_of_mem ht]
  · simp only [centeredFixedBathResponse,indicator_of_notMem ht,ENNReal.ofReal_zero]

theorem centeredFixedBathResponse_tendsto {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (K : ℝ→ℝ)
    (hC : Continuous K) (hI : Integrable K) (he : Function.Even K)
    (hp : ∀ t,0≤K t) (hm : AntitoneOn K (Ici (0:ℝ))) (hs : (∫ t,K t)<Γ) (t : ℝ) :
    Tendsto (fun β : ℝ=>centeredFixedBathResponse μ β K t) atTop (𝓝 (uncappedFreeLineValue μ K t)) := by
  apply (physicalFixedBath_uncapped_circle_to_line prior hΓ K hC hI he hp hm hs t).congr'
  filter_upwards [eventually_ge_atTop (2*|t|+1)] with β hβ
  have h : |t|<β/2 := by linarith
  exact (indicator_of_mem (show t∈centeredPeriod β from ⟨(abs_lt.mp h).1.le,(abs_lt.mp h).2⟩) _).symm

/-- The exact fixed-input open line is integrable as a consequence of
the original strictly subcritical renewal comparison, not as an output
spectral or summability hypothesis. -/
theorem physicalFixedBath_free_line_integrable {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (K : ℝ→ℝ)
    (hC : Continuous K) (hI : Integrable K) (he : Function.Even K)
    (hp : ∀ t,0≤K t) (hm : AntitoneOn K (Ici (0:ℝ))) (hs : (∫ t,K t)<Γ) :
    Integrable (uncappedFreeLineValue μ K) := by
  obtain ⟨B,hB,hBβ⟩ := physicalFixedBath_uniform_circle_mass prior hΓ K hC hI he hp hm hs
  let G (β : ℝ) (t : ℝ) := ENNReal.ofReal (centeredFixedBathResponse μ β K t)
  have hG (β : ℝ) : Measurable (G β) :=
    (fixedBathCenteredResponse_meas prior hΓ hC hI he hp hm).ennreal_ofReal
  have hA : ∀ᵐ t ∂volume,Tendsto (fun β : ℝ=>G β t) atTop
      (𝓝 (ENNReal.ofReal (uncappedFreeLineValue μ K t))) :=
    Eventually.of_forall fun t=>ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (centeredFixedBathResponse_tendsto prior hΓ K hC hI he hp hm hs t)
  have hU : ∀ᶠ β in atTop,(∫⁻ t,G β t)≤B := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with β hb
    exact (fixedBathCenteredResponse_lintegral (μ:=μ) β K).trans_le (hBβ β hb)
  have hL : (∫⁻ t,ENNReal.ofReal (uncappedFreeLineValue μ K t))≤B := by
    calc
      _ = ∫⁻ t,liminf (fun β : ℝ=>G β t) atTop :=
        lintegral_congr_ae (hA.mono fun _ hh=>hh.liminf_eq.symm)
      _ ≤ liminf (fun β : ℝ=>∫⁻ t,G β t) atTop := lintegral_liminf_le hG
      _ ≤ _ := liminf_le_of_frequently_le' hU.frequently
  have hKb (t : ℝ) : |K t|≤K 0 := by
    rw [abs_of_nonneg (hp t)]
    by_cases ht : 0≤t
    · exact hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
    · have hh : 0≤-t := neg_nonneg.mpr (le_of_not_ge ht)
      rw [←he t]
      exact hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hh) hh
  refine ⟨(uncappedFreeLineValue_meas (μ:=μ) hC.measurable).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall
    (uncappedFreeLineValue_nonneg prior hΓ hC.measurable (hp 0) hKb hp))]
  exact hL.trans_lt (lt_top_iff_ne_top.mpr hB)

end SKCold
end
#print axioms SKCold.centeredFixedBathResponse_tendsto
#print axioms SKCold.physicalFixedBath_free_line_integrable
