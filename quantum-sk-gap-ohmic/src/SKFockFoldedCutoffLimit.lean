module

public import SKFockFoldedOscillatorBath

@[expose] public section

namespace SKFock

open MeasureTheory Set Filter
open scoped Topology

noncomputable def thermalCutoffBare (μ : Measure ℝ) (β : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ j : Fin ((n+1)^2), cutoffWeight μ n j * periodicOsc (cutoffGrid n j) β t

noncomputable def thermalSpectralBare (μ : Measure ℝ) (β t : ℝ) : ℝ :=
  ∫ w, periodicOsc w β t ∂μ

theorem thermalCutoffBare_measurable (μ : Measure ℝ) (β : ℝ) (n : ℕ) :
    Measurable (thermalCutoffBare μ β n) := by
  unfold thermalCutoffBare periodicOsc physicalCutoffPhase foldedOsc
  apply Finset.measurable_sum
  intro j _
  fun_prop

theorem thermalSpectralBare_measurable (μ : Measure ℝ) [IsFiniteMeasure μ] (β : ℝ) :
    Measurable (thermalSpectralBare μ β) := by
  unfold thermalSpectralBare
  have hm : Measurable (fun p : ℝ × ℝ => periodicOsc p.2 β p.1) := by
    unfold periodicOsc physicalCutoffPhase foldedOsc
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem thermalCutoffBare_eq (μ : Measure ℝ) [IsFiniteMeasure μ] (β : ℝ) (n : ℕ) (t : ℝ) :
    thermalCutoffBare μ β n t =
      ∫ w, (cutoffActive n).indicator (fun w => periodicOsc (cutoffRounded n w) β t) w ∂μ := by
  unfold thermalCutoffBare
  simp_rw [cutoff_partition_eq n (fun w => periodicOsc w β t)]
  rw [integral_finsetSum Finset.univ (fun j _ =>
    (integrable_const _).indicator (cutoffCell_measurable n j))]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_indicator (cutoffCell_measurable n j), setIntegral_const]
  rfl

theorem thermalSpectral_single_int (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hpos : ∀ᵐ w ∂μ, 0<w) (hχ : Integrable (fun w => 2/w) μ)
    {β : ℝ} (hb : 0<β) (t : ℝ) : Integrable (fun w => periodicOsc w β t) μ := by
  have hI : Integrable (fun w : ℝ => 2*(1+1/(w*β))) μ := by
    have hh := (integrable_const (2 : ℝ)).add (hχ.mul_const (1/β))
    refine hh.congr (Eventually.of_forall fun w => ?_)
    change 2+2/w*(1/β) = 2*(1+1/(w*β))
    rw [div_mul_div_comm]
    ring
  have hm : Measurable (fun w => periodicOsc w β t) := by unfold periodicOsc foldedOsc; fun_prop
  refine hI.mono' hm.aestronglyMeasurable ?_
  filter_upwards [hpos] with w hw
  have ht := physicalCutoffPhase_range hb t
  unfold periodicOsc
  rw [Real.norm_of_nonneg (foldedOsc_nonneg hw hb _)]
  exact foldedOsc_uniform_bound hw hb ht.1 ht.2.le

theorem thermalCutoffBare_order (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hpos : ∀ᵐ w ∂μ, 0<w) (hχ : Integrable (fun w => 2/w) μ)
    {β : ℝ} (hb : 0<β) (n : ℕ) (t : ℝ) :
    0≤thermalCutoffBare μ β n t ∧ thermalCutoffBare μ β n t≤thermalSpectralBare μ β t := by
  rw [thermalCutoffBare_eq]
  have hn : ∀ᵐ w ∂μ, 0 ≤ (cutoffActive n).indicator (fun w => periodicOsc (cutoffRounded n w) β t) w := by
    filter_upwards [hpos] with w hw
    by_cases h : w ∈ cutoffActive n
    · rw [indicator_of_mem h]
      exact foldedOsc_nonneg (hw.trans_le (cutoffRounded_bounds n w hw.le).1) hb _
    · exact (indicator_of_notMem h _).ge
  refine ⟨integral_nonneg_of_ae hn, integral_mono_of_nonneg hn (thermalSpectral_single_int μ hpos hχ hb t) ?_⟩
  filter_upwards [hpos] with w hw
  by_cases h : w ∈ cutoffActive n
  · rw [indicator_of_mem h]
    have ht := physicalCutoffPhase_range hb t
    exact foldedOsc_antitone hw (cutoffRounded_bounds n w hw.le).1 hb ht.1 ht.2.le
  · rw [indicator_of_notMem h]
    exact foldedOsc_nonneg hw hb _

theorem thermalSpectralBare_full_mass (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hpos : ∀ᵐ w ∂μ, 0<w) (hχ : Integrable (fun w => 2/w) μ)
    {β : ℝ} (hb : 0<β) :
    IntervalIntegrable (thermalSpectralBare μ β) volume 0 β ∧
      (∫ t in 0..β, thermalSpectralBare μ β t) = ∫ w, 2/w ∂μ := by
  let ρ : Measure ℝ := volume.restrict (Ioc 0 β)
  have hm : AEStronglyMeasurable (Function.uncurry (fun w t => periodicOsc w β t)) (μ.prod ρ) := by
    apply Measurable.aestronglyMeasurable
    unfold Function.uncurry periodicOsc foldedOsc physicalCutoffPhase
    fun_prop
  have hi : Integrable (Function.uncurry (fun w t => periodicOsc w β t)) (μ.prod ρ) := by
    apply (integrable_prod_iff hm).mpr
    constructor
    · filter_upwards [hpos] with w hw
      change IntegrableOn (periodicOsc w β) (Ioc 0 β) volume
      have hc : Continuous (foldedOsc w β) := by unfold foldedOsc; fun_prop
      apply (hc.intervalIntegrable 0 β).1.congr_fun _ measurableSet_Ioc
      intro t ht
      exact (periodicOsc_agree w β t hb (Ioc_subset_Icc_self ht)).symm
    · apply hχ.congr
      filter_upwards [hpos] with w hw
      have hn (t : ℝ) : ‖periodicOsc w β t‖=periodicOsc w β t :=
        Real.norm_of_nonneg (foldedOsc_nonneg hw hb _)
      simpa only [Function.uncurry, hn, ρ, ← intervalIntegral.integral_of_le hb.le] using
        (periodicOsc_integral hw hb).symm
  have hI : Integrable (thermalSpectralBare μ β) ρ := hi.integral_prod_right
  refine ⟨⟨hI,by simp [Ioc_eq_empty_of_le hb.le]⟩,?_⟩
  rw [intervalIntegral.integral_of_le hb.le]
  unfold thermalSpectralBare
  rw [← integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards [hpos] with w hw
  exact (intervalIntegral.integral_of_le hb.le).symm.trans (periodicOsc_integral hw hb)

theorem thermalCutoffBare_full_mass (μ : Measure ℝ) {β : ℝ} (hb : 0<β) (n : ℕ) :
    IntervalIntegrable (thermalCutoffBare μ β n) volume 0 β ∧
      (∫ t in 0..β, thermalCutoffBare μ β n t) =
        ∑ j : Fin ((n+1)^2), 2*cutoffGrid n j*(Real.sqrt (cutoffWeight μ n j))^2/((cutoffGrid n j)^2+0) := by
  have hj (j : Fin ((n+1)^2)) : IntervalIntegrable (periodicOsc (cutoffGrid n j) β) volume 0 β := by
    have hc : Continuous (foldedOsc (cutoffGrid n j) β) := by unfold foldedOsc; fun_prop
    refine ⟨(hc.intervalIntegrable 0 β).1.congr_fun (fun t ht =>
      (periodicOsc_agree _ _ t hb (Ioc_subset_Icc_self ht)).symm) measurableSet_Ioc,?_⟩
    simp [Ioc_eq_empty_of_le hb.le]
  constructor
  · unfold thermalCutoffBare
    have h := IntervalIntegrable.sum (f := fun j t => cutoffWeight μ n j *
      periodicOsc (cutoffGrid n j) β t) Finset.univ (fun j _ => (hj j).const_mul _)
    have he : (∑ j : Fin ((n+1)^2), fun t : ℝ => cutoffWeight μ n j *
        periodicOsc (cutoffGrid n j) β t) =
        fun t : ℝ => ∑ j : Fin ((n+1)^2), cutoffWeight μ n j *
          periodicOsc (cutoffGrid n j) β t := by
      funext t
      rw [Finset.sum_apply]
    rwa [he] at h
  · unfold thermalCutoffBare
    rw [intervalIntegral.integral_finsetSum (fun j _ => (hj j).const_mul _)]
    apply Finset.sum_congr rfl
    intro j _
    rw [intervalIntegral.integral_const_mul,periodicOsc_integral (cutoffGrid_pos n j) hb]
    have hW : 0≤cutoffWeight μ n j := measureReal_nonneg
    have hg := (cutoffGrid_pos n j).ne'
    rw [Real.sq_sqrt hW,add_zero]
    field_simp [hg]

/-- Exact periodic bath cutoff error is the ordinary zero-frequency
discretization error, hence convergence is uniform in β at the physical
L¹-on-one-circle scale. No spin law identification is used. -/
theorem thermalCutoffBare_L1_uniform_in_beta (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hpos : ∀ᵐ w ∂μ, 0<w) (hχ : Integrable (fun w => 2/w) μ) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ β, 0<β → ∀ n,
      (∫ t in 0..β, |thermalSpectralBare μ β t-thermalCutoffBare μ β n t|)=e n := by
  let A (n : ℕ) := ∑ j : Fin ((n+1)^2),
    2*cutoffGrid n j*(Real.sqrt (cutoffWeight μ n j))^2/((cutoffGrid n j)^2+0)
  let χ := ∫ w, 2/w ∂μ
  have hlim := (original_bare_cutoff_axis μ hpos hχ 0 le_rfl).1
  have hbar : (∫ w, bareKernel 0 w ∂μ) = χ :=
    integral_congr_ae (hpos.mono fun w hw => bareKernel_zero w hw)
  rw [hbar] at hlim
  let e (n : ℕ) := χ-A n
  have ht : Tendsto e atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := χ)).sub hlim
    simpa only [sub_self] using h
  refine ⟨e,ht,?_⟩
  intro β hb n
  obtain ⟨hK,iK⟩ := thermalSpectralBare_full_mass μ hpos hχ hb
  obtain ⟨hL,iL⟩ := thermalCutoffBare_full_mass μ hb n
  calc
    _ = ∫ t in 0..β, thermalSpectralBare μ β t-thermalCutoffBare μ β n t := by
      apply intervalIntegral.integral_congr
      intro t _
      exact abs_of_nonneg (sub_nonneg.mpr (thermalCutoffBare_order μ hpos hχ hb n t).2)
    _ = e n := by rw [intervalIntegral.integral_sub hK hL,iK,iL]

end SKFock

#print axioms SKFock.thermalCutoffBare_order
#print axioms SKFock.thermalCutoffBare_L1_uniform_in_beta
