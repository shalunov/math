module
public import SKColdPhysicalMinimal

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked SKCold.Current
open scoped Classical
namespace SKCold

theorem meshFreeBond_mono_threshold {r s : ℝ} (hr : 0≤r) (hrs : r≤s) (hs : s<1) :
    meshFreeBond r≤meshFreeBond s := by
  have hd₁ : 0<1-r := sub_pos.mpr (hrs.trans_lt hs)
  have hd₂ : 0<1-s := sub_pos.mpr hs
  have hpos : 0<(1+r)/(1-r) := div_pos (by linarith) hd₁
  have hratio : (1+r)/(1-r)≤(1+s)/(1-s) := by
    apply (div_le_div_iff₀ hd₁ hd₂).mpr
    nlinarith
  exact div_le_div_of_nonneg_right (Real.strictMonoOn_log.monotoneOn hpos (hpos.trans_le hratio) hratio)
    (by norm_num)

theorem meshFreeBond_antitone_rate {r s h : ℝ} (hr : 0<r) (hrs : r≤s) (hh : 0<h) :
    meshFreeBond (rho s h)≤meshFreeBond (rho r h) := by
  have h0 := rho_range hr hh
  apply meshFreeBond_mono_threshold (Real.exp_pos _).le _ h0.2
  unfold rho
  exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hrs) hh.le])

/-- Exact physical rate ordering on any fixed free window, with the same
retarded bath and the distinct genuine telegraph priors. Only the actual
free-backbone coefficient is changed before the common mesh limit. -/
theorem physicalFreeWindow_pair_antitone_rate
    {μ₁ μ₂ : Measure PathP} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {r s T u v : ℝ} (prior₁ : RateP r μ₁) (prior₂ : RateP s μ₂)
    (hr : 0<r) (hrs : r≤s) (hu : u∈Icc (-T) T) (hv : v∈Icc (-T) T)
    {K : ColdIterBath} (hKn : ∀ x,0≤K.val x) :
    freeResponse μ₂ T K.val (fun y=>signP y u*signP y v)≤
    freeResponse μ₁ T K.val (fun y=>signP y u*signP y v) := by
  let β := 2*(T+1)
  have hT₀ : 0≤T := by linarith [hu.1,hu.2]
  have hβ : 0<β := by dsimp [β]; linarith
  have hT : T<β/2 := by dsimp [β]; linarith
  apply le_of_tendsto_of_tendsto'
    (aliasGibbsPair_open_limit (μ:=μ₂) hβ hT hu hv K.property.1 K.property.2)
    (aliasGibbsPair_open_limit (μ:=μ₁) hβ hT hu hv K.property.1 K.property.2)
  intro m
  have hs := hr.trans_le hrs
  rw [aliasGibbsPair_open μ₂ prior₂ hs hβ T m K.property.1 zero_le_one K.property.2,
    aliasGibbsPair_open μ₁ prior₁ hr hβ T m K.property.1 zero_le_one K.property.2]
  apply originalSpin_expect_boundary_delete
  · intro e
    cases e with
    | inl i =>
      have h := rho_range hs (circleCellStep_pos hβ m)
      exact meshFreeBond_nonneg h.1 h.2
    | inr i => exact sampleRetardedMatrix_nonneg _ _ hKn i.1 i.2
  · intro e
    cases e with
    | inl i => exact meshFreeBond_antitone_rate hr hrs (circleCellStep_pos hβ m)
    | inr i => exact le_rfl

theorem physicalFreeLineUpdate_antitone_rate
    {μ₁ μ₂ : Measure PathP} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {r s : ℝ} (prior₁ : RateP r μ₁) (prior₂ : RateP s μ₂)
    (hr : 0<r) (hrs : r≤s) {K : ColdIterBath} (hn : ∀ t,0≤K.val t) (t : ℝ) :
    (physicalFreeLineUpdate μ₂ K).val t≤(physicalFreeLineUpdate μ₁ K).val t := by
  change (⨆ T : ℕ,containedFreeWindowResponse μ₂ K T t)≤
    (⨆ T : ℕ,containedFreeWindowResponse μ₁ K T t)
  have hb : BddAbove (range fun d : ℕ => containedFreeWindowResponse μ₁ K d t) := by
    refine ⟨1,?_⟩
    rintro x ⟨d,rfl⟩
    exact (abs_le.mp (containedFreeWindowResponse_abs K d t)).2
  apply ciSup_le
  intro T
  apply le_trans ?_ (le_ciSup hb T)
  unfold containedFreeWindowResponse
  by_cases hT : |t|<(T:ℝ)
  · rw [if_pos hT,if_pos hT]
    exact physicalFreeWindow_pair_antitone_rate prior₁ prior₂ hr hrs
      ⟨neg_nonpos.mpr (Nat.cast_nonneg T),Nat.cast_nonneg T⟩
      ⟨(abs_lt.mp hT).1.le,(abs_lt.mp hT).2.le⟩ hn
  · simp only [if_neg hT,le_refl]

theorem physicalLineLeast_antitone_rate
    {μ₁ μ₂ : Measure PathP} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {r s : ℝ} (prior₁ : RateP r μ₁) (prior₂ : RateP s μ₂)
    (hr : 0<r) (hrs : r≤s) (t : ℝ) :
    (physicalLineLeast μ₂).val t≤(physicalLineLeast μ₁).val t := by
  have hN (t : ℝ) : 0≤(physicalLineLeast μ₁).val t :=
    depthSupBath_nonneg _ (physicalFreeLineIter_nonneg prior₁ hr) t
  exact physicalLineLeast_le_super prior₂ (hr.trans_le hrs) hN
    (fun u=>(physicalFreeLineUpdate_antitone_rate prior₁ prior₂ hr hrs hN u).trans_eq
      (physicalLineLeast_fixed prior₁ hr u)) t

end SKCold
end
#print axioms SKCold.meshFreeBond_antitone_rate
#print axioms SKCold.physicalFreeWindow_pair_antitone_rate
#print axioms SKCold.physicalFreeLineUpdate_antitone_rate
#print axioms SKCold.physicalLineLeast_antitone_rate
