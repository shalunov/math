module
public import SKNativeOpenOrderedMass
public import SKNativeThresholdOriginalComposition

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped ENNReal Classical
namespace SKCold

/-- Cofinal full-line mass of the original containing open boxes, clipped
only outside the box. Dominated by the actual cofinal response itself,
not by a constant or by a common convolution majorant. -/
theorem physical_open_mass_tendsto {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (K : ColdIterBath)
    (hn : ∀ t,0≤K.val t) (hI : Integrable (physicalFreeLineUpdate μ K).val) :
    Tendsto (fun T : ℕ=>∫ t,orderedWindowPair μ T K 0 t ∂freeTime T) atTop
      (𝓝 (lineMass (physicalFreeLineUpdate μ K))) := by
  let F (T : ℕ) (t : ℝ) := containedFreeWindowResponse μ K T t
  let G (T : ℕ) (t : ℝ) :=
    (Icc (-(T:ℝ)) (T:ℝ)).indicator (orderedWindowPair μ T K 0) t
  let C := physicalFreeLineUpdate μ K
  have hF (t : ℝ) : Monotone (fun T=>F T t) := by
    intro T U hTU
    by_cases ht : |t|<(T:ℝ)
    · have hu : |t|<(U:ℝ) := ht.trans_le (by exact_mod_cast hTU)
      simp only [F,containedFreeWindowResponse,if_pos ht,if_pos hu]
      exact containingWindow_pair_size_mono prior hΓ (by exact_mod_cast hTU)
        ⟨neg_nonpos.mpr (Nat.cast_nonneg T),Nat.cast_nonneg T⟩ (abs_le.mp ht.le) hn
    · change containedFreeWindowResponse μ K T t≤containedFreeWindowResponse μ K U t
      rw [containedFreeWindowResponse,if_neg ht]
      exact (abs_le.mp (containedFreeWindowResponse_abs K U t)).1
  have hFL (t : ℝ) : Tendsto (fun T=>F T t) atTop (𝓝 (C.val t)) := by
    apply tendsto_atTop_ciSup (hF t)
    refine ⟨1,?_⟩
    rintro x ⟨T,rfl⟩
    exact (abs_le.mp (containedFreeWindowResponse_abs K T t)).2
  have hGL (t : ℝ) : Tendsto (fun T=>G T t) atTop (𝓝 (C.val t)) := by
    apply (hFL t).congr'
    obtain ⟨N,hN⟩ := exists_nat_gt |t|
    filter_upwards [eventually_ge_atTop N] with T hNT
    have h : |t|<(T:ℝ) := hN.trans_le (by exact_mod_cast hNT)
    have ht : t∈Icc (-(T:ℝ)) (T:ℝ) := abs_le.mp h.le
    change containedFreeWindowResponse μ K T t=
      (Icc (-(T:ℝ)) (T:ℝ)).indicator (orderedWindowPair μ T K 0) t
    rw [containedFreeWindowResponse,if_pos h,indicator_of_mem ht]
    rfl
  have hGm (T : ℕ) : Measurable (G T) :=
    (orderedWindowPair_left_meas T K 0).indicator measurableSet_Icc
  have hGb (T : ℕ) (t : ℝ) : ‖G T t‖≤C.val t := by
    change ‖(Icc (-(T:ℝ)) (T:ℝ)).indicator (orderedWindowPair μ T K 0) t‖≤C.val t
    by_cases ht : t∈Icc (-(T:ℝ)) (T:ℝ)
    · have h0 : (0:ℝ)∈Icc (-(T:ℝ)) (T:ℝ) :=
        ⟨neg_nonpos.mpr (Nat.cast_nonneg T),Nat.cast_nonneg T⟩
      rw [indicator_of_mem ht,Real.norm_eq_abs,abs_of_nonneg (orderedWindowPair_nonneg prior hΓ K hn h0 ht)]
      simpa only [sub_zero] using physicalWindow_pair_le_line_lag prior hΓ K hn h0 ht
    · rw [indicator_of_notMem ht,norm_zero]
      exact (physicalFreeLineUpdate_pos prior hΓ hn t).le
  have h := tendsto_integral_of_dominated_convergence C.val
    (fun T=>(hGm T).aestronglyMeasurable) hI
    (fun T=>Eventually.of_forall (hGb T)) (Eventually.of_forall hGL)
  have he (T : ℕ) : (∫ t,G T t)=∫ t,orderedWindowPair μ T K 0 t ∂freeTime T :=
    integral_indicator measurableSet_Icc
  simpa only [he,lineMass] using h

/-- The exact R102 ordered physical free-line comparison, in ordinary
time and including genuine integrability. No spectral, even, continuity,
or oscillator-calendar compatibility premise is used. -/
theorem actual_ordered_line_mass {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 1<Γ) : OrderedLineMass μ := by
  intro K J hK hKJ hKI hJI hCap
  have hg : 0<Γ := zero_lt_one.trans hΓ
  have hJ (t : ℝ) : 0≤J.val t := (hK t).trans (hKJ t)
  have hM := (lineMass_mono hKI hJI hKJ).trans hCap
  have hKLine := (physicalFreeLineUpdate_integrated_row_bound prior hg K hKI hK (hM.trans_lt hΓ)).1
  have hJLine := (physicalFreeLineUpdate_integrated_row_bound prior hg J hJI hJ (hCap.trans_lt hΓ)).1
  refine ⟨hJLine,?_⟩
  have hk := physical_open_mass_tendsto prior hg K hK hKLine
  have hj := physical_open_mass_tendsto prior hg J hJ hJLine
  apply le_of_tendsto_of_tendsto' (hj.sub hk)
    ((tendsto_const_nhds.mul hk).mul tendsto_const_nhds)
  intro T
  exact physical_window_ordered_mass prior hg (Nat.cast_nonneg T) K J hK hKJ hKI hJI hJLine

theorem actual_canonical_threshold_from_enhanced_and_exclusion
    (μ : ℝ→Measure PathP) [∀ r,IsProbabilityMeasure (μ r)] (prior : RateFamily μ)
    (hUpper : EnhancedLineInverse (μ (19/10)) (19/10))
    (hNo : ¬ (150069/100000 : ℝ)∈PhysicalCapRates μ) :
    let g := PhysicalCapThreshold μ
    PhysicalCapRates μ=Ici g ∧
    (150069/100000 : ℝ)<g ∧ g≤(19/10:ℝ) ∧ g<2 ∧
    lineMass (physicalLineLeast (μ g))=1 ∧
    ∀ r>g,lineMass (physicalLineLeast (μ r))<1 :=
  actual_canonical_threshold_from_rows μ prior (fun r hr=>originalContainingWindowSizeMono (prior r hr) hr)
    (fun r hr=>actual_ordered_line_mass (prior r (zero_lt_one.trans hr)) hr) hUpper hNo

end SKCold
end
#print axioms SKCold.physical_open_mass_tendsto
#print axioms SKCold.actual_ordered_line_mass
#print axioms SKCold.actual_canonical_threshold_from_enhanced_and_exclusion
