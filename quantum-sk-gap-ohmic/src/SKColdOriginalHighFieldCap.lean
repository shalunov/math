module
public import SKColdOpenArrayRow
public import SKColdAliasRetardedRowMass
public import SKNativeThresholdWindowMonotone
public import SKNativeThresholdCap
public import SKColdPhysicalLinePositive

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Finset Passive Transfer Marked
open scoped ENNReal Classical BigOperators
namespace SKCold
open Current

private theorem aliasOpenRow_integral_le {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ β T χ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β) (hT : T<β/2)
    (K : ColdIterBath) (hI : Integrable K.val) (hn : ∀ t,0≤K.val t)
    (hχ : χ=∫ u,K.val u) (m : ℕ)
    (hFine : ∀ t∈Icc (-T) T,(circleCellIndex β m t).val<m+1)
    (hM : χ<(Γ⁻¹+circleCellStep β m)⁻¹) (s : ℝ) :
    (∫⁻ t,ENNReal.ofReal (aliasGibbsPair μ β T K.val m s t) ∂freeTime T)≤
      ENNReal.ofReal (((Γ⁻¹+circleCellStep β m)⁻¹-χ)⁻¹) := by
  let δ := circleCellStep β m
  let tag := circleCellTag β m
  let x : Fin (m+1)→ℝ := fun i=>circleCellSite β m i.castSucc
  let B := sampleRetardedMatrix tag T K.val
  let g := meshFreeBond (rho Γ δ)
  let Q (b : Fin (m+1)) := spinExpect (bondAction (meshSrc m) (meshDst m) (openMatrixJ g B))
    (endpointParity (tag s) b)
  let F (t : ℝ) := ENNReal.ofReal (aliasGibbsPair μ β T K.val m s t)
  have hh : 0<δ := circleCellStep_pos hβ m
  have hg : 0≤g := meshFreeBond_nonneg (rho_range hΓ hh).1 (rho_range hΓ hh).2
  have hc : 0≤χ := hχ.symm ▸ integral_nonneg hn
  have ht : Measurable tag := circleCellTag_meas β m
  have hx : regular δ x := by
    intro i j
    simp only [x,circleCellSite,Fin.val_castSucc,δ]
    ring
  have hB (i j : Fin (m+1)) : 0≤B i j := sampleRetardedMatrix_nonneg tag T hn i j
  have hQ (b : Fin (m+1)) : 0≤Q b := original_open_array_pair_nonneg hg hB _ _
  have hF (t : ℝ) : F t=ENNReal.ofReal (Q (tag t)) := by
    unfold F
    rw [aliasGibbsPair_open μ prior hΓ hβ T m K.property.1 zero_le_one K.property.2 s t]
  have hFm : Measurable F := by
    have he : F=(fun b=>ENNReal.ofReal (Q b))∘tag := funext hF
    rw [he]
    exact Measurable.of_discrete.comp ht
  have hTag (b : Fin (m+1)) : physicalTagTime tag T b univ≤ENNReal.ofReal δ :=
    circleCellTagTime_le_step hβ hT hFine b
  have hRows (a : Fin (m+1)) : (∑ b : Fin (m+1),(B a b+B b a)/δ)≤χ := by
    rw [hχ]
    exact sampleRetardedMatrix_combined_row_le ht T hh K.property.1 hI zero_le_one K.property.2 hn hTag a
  have hInt : (∑ b : Fin (m+1),δ*Q b)≤((Γ⁻¹+δ)⁻¹-χ)⁻¹ :=
    original_open_array_integrated_row_cap prior hΓ hh hc hM hx B hB hRows (tag s)
  have hPart (b : Fin (m+1)) :
      (∫⁻ t,F t ∂physicalTagTime tag T b)=ENNReal.ofReal (Q b)*physicalTagTime tag T b univ := by
    rw [←lintegral_const (μ:=physicalTagTime tag T b) (ENNReal.ofReal (Q b))]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=freeTime T) (ht (measurableSet_singleton b))] with t ht'
    have hb : tag t=b := ht'
    rw [hF,hb]
  change (∫⁻ t,F t ∂freeTime T)≤_
  rw [←physicalTagTime_lintegral_sum ht T hFm]
  calc
    _ = ∑ b : Fin (m+1),ENNReal.ofReal (Q b)*physicalTagTime tag T b univ := Finset.sum_congr rfl (fun b _=>hPart b)
    _ ≤ ∑ b : Fin (m+1),ENNReal.ofReal (Q b)*ENNReal.ofReal δ := by
      apply Finset.sum_le_sum
      intro b _
      exact mul_le_mul_of_nonneg_left (hTag b) zero_le
    _ = ENNReal.ofReal (∑ b : Fin (m+1),δ*Q b) := by
      rw [ENNReal.ofReal_sum_of_nonneg (f:=fun b=>δ*Q b) (fun b _=>mul_nonneg hh.le (hQ b))]
      apply Finset.sum_congr rfl
      intro b _
      rw [ENNReal.ofReal_mul hh.le,mul_comm]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hInt

/-- Sharp unenhanced continuum row estimate at a genuine original open
window. Unlike fixed-input winding bounds this holds for all nonnegative
integrable bounded measurable inputs, independently of their spectral cone. -/
theorem physicalFreeWindow_integrated_row_bound {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ T s : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hs : s∈Icc (-T) T)
    (K : ColdIterBath) (hI : Integrable K.val) (hn : ∀ t,0≤K.val t)
    (hStrict : lineMass K<Γ) :
    (∫⁻ t,ENNReal.ofReal (freeResponse μ T K.val (fun y=>signP y s*signP y t)) ∂freeTime T)≤
      ENNReal.ofReal ((Γ-lineMass K)⁻¹) := by
  let β := 2*(T+1)
  let χ := lineMass K
  let A (m : ℕ) (t : ℝ) := ENNReal.ofReal (aliasGibbsPair μ β T K.val m s t)
  let B (m : ℕ) := ENNReal.ofReal (((Γ⁻¹+circleCellStep β m)⁻¹-χ)⁻¹)
  have hT0 : 0≤T := by linarith [hs.1,hs.2]
  have hβ : 0<β := by dsimp [β]; linarith
  have hT : T<β/2 := by dsimp [β]; linarith
  have hΓi : Tendsto (fun m=>(Γ⁻¹+circleCellStep β m)⁻¹) atTop (𝓝 Γ) := by
    simpa only [add_zero,inv_inv] using
      ((circleCellStep_tendsto β).const_add (Γ⁻¹)).inv₀ (by simp [hΓ.ne'])
  have hB : Tendsto B atTop (𝓝 (ENNReal.ofReal ((Γ-χ)⁻¹))) :=
    ENNReal.tendsto_ofReal ((hΓi.sub_const χ).inv₀ (sub_pos.mpr hStrict).ne')
  have hU : ∀ᶠ m in atTop,(∫⁻ t,A m t ∂freeTime T)≤B m := by
    filter_upwards [circleCellInterior_not_terminal hβ hT,hΓi.eventually (lt_mem_nhds hStrict)] with m hF hM
    exact aliasOpenRow_integral_le prior hΓ hβ hT K hI hn rfl m hF hM s
  have hA (m : ℕ) : Measurable (A m) := by
    let Q (b : Fin (m+1)) := ENNReal.ofReal (spinExpect (bondAction (meshSrc m) (meshDst m)
      (openMatrixJ (meshFreeBond (rho Γ (circleCellStep β m)))
        (sampleRetardedMatrix (circleCellTag β m) T K.val))) (endpointParity (circleCellTag β m s) b))
    have hEq : A m=Q∘circleCellTag β m := by
      funext t
      unfold A Q
      simp only [Function.comp_apply]
      rw [aliasGibbsPair_open μ prior hΓ hβ T m K.property.1 zero_le_one K.property.2 s t]
    rw [hEq]
    exact Measurable.of_discrete.comp (circleCellTag_meas β m)
  have hLim : ∀ᵐ t ∂freeTime T,
      Tendsto (fun m=>A m t) atTop (𝓝 (ENNReal.ofReal (freeResponse μ T K.val (fun y=>signP y s*signP y t)))) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(-T)) (b:=T))] with t ht
    exact ENNReal.tendsto_ofReal (aliasGibbsPair_open_limit (μ:=μ) hβ hT hs ht K.property.1 K.property.2)
  calc
    _ = ∫⁻ t,liminf (fun m=>A m t) atTop ∂freeTime T := lintegral_congr_ae (hLim.mono fun _ h=>h.liminf_eq.symm)
    _ ≤ liminf (fun m=>∫⁻ t,A m t ∂freeTime T) atTop := lintegral_liminf_le hA
    _ ≤ liminf B atTop := liminf_le_liminf hU
    _ = _ := hB.liminf_eq

/-- The actual containing-window open-line update has the rigorous
ordinary renewal row cap with no assumption of spectrality, continuity,
evenness or decreasing tails for the bath or for its output. -/
theorem physicalFreeLineUpdate_integrated_row_bound {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (K : ColdIterBath) (hI : Integrable K.val)
    (hn : ∀ t,0≤K.val t) (hStrict : lineMass K<Γ) :
    Integrable (physicalFreeLineUpdate μ K).val ∧ lineMass (physicalFreeLineUpdate μ K)≤(Γ-lineMass K)⁻¹ := by
  let G := physicalFreeLineUpdate μ K
  let F (T : ℕ) : ColdIterBath := ⟨containedFreeWindowResponse μ K T,
    containedFreeWindowResponse_meas K T,containedFreeWindowResponse_abs K T⟩
  have hM (t : ℝ) : Monotone (fun T=> (F T).val t) := by
    intro T U hTU
    by_cases ht : |t|<(T:ℝ)
    · have hu : |t|<(U:ℝ) := ht.trans_le (by exact_mod_cast hTU)
      change containedFreeWindowResponse μ K T t≤containedFreeWindowResponse μ K U t
      rw [containedFreeWindowResponse,containedFreeWindowResponse,if_pos ht,if_pos hu]
      exact containingWindow_pair_size_mono prior hΓ (by exact_mod_cast hTU)
        ⟨neg_nonpos.mpr (Nat.cast_nonneg T),Nat.cast_nonneg T⟩
        (abs_le.mp ht.le) hn
    · change containedFreeWindowResponse μ K T t≤containedFreeWindowResponse μ K U t
      rw [containedFreeWindowResponse,if_neg ht]
      exact (abs_le.mp (containedFreeWindowResponse_abs K U t)).1
  have hG (t : ℝ) : ENNReal.ofReal (G.val t)=⨆ T : ℕ,ENNReal.ofReal ((F T).val t) := by
    exact tendsto_nhds_unique (ENNReal.tendsto_ofReal (depthSupBath_tendsto F t (hM t)))
      (tendsto_atTop_iSup (fun _ _ h=>ENNReal.ofReal_le_ofReal (hM t h)))
  have hFn (T : ℕ) : (∫⁻ t,ENNReal.ofReal ((F T).val t))≤ENNReal.ofReal ((Γ-lineMass K)⁻¹) := by
    let A := {t : ℝ | |t|<(T:ℝ)}
    have hA : MeasurableSet A := measurableSet_lt (by fun_prop : Measurable (fun t : ℝ=>|t|)) measurable_const
    let f (t : ℝ) := ENNReal.ofReal (freeResponse μ (T:ℝ) K.val (fun y=>signP y 0*signP y t))
    have hCon : ∀ t, ENNReal.ofReal ((F T).val t)=A.indicator f t := by
      intro t
      by_cases h : |t|<(T:ℝ)
      · have hh : t∈A := h
        change ENNReal.ofReal (containedFreeWindowResponse μ K T t)=A.indicator f t
        rw [containedFreeWindowResponse,if_pos h,indicator_of_mem hh]
      · have hh : t∉A := h
        change ENNReal.ofReal (containedFreeWindowResponse μ K T t)=A.indicator f t
        rw [containedFreeWindowResponse,if_neg h,indicator_of_notMem hh]
        exact ENNReal.ofReal_eq_zero.mpr (by norm_num)
    simp_rw [hCon]
    rw [lintegral_indicator hA]
    calc
      _ ≤ ∫⁻ t in Icc (-(T:ℝ)) (T:ℝ),f t :=
        lintegral_mono_set (fun t ht=>abs_le.mp (le_of_lt ht))
      _ ≤ _ := physicalFreeWindow_integrated_row_bound prior hΓ
        ⟨neg_nonpos.mpr (Nat.cast_nonneg T),Nat.cast_nonneg T⟩ K hI hn hStrict
  have hMass : (∫⁻ t,ENNReal.ofReal (G.val t))≤ENNReal.ofReal ((Γ-lineMass K)⁻¹) := by
    simp_rw [hG]
    rw [lintegral_iSup (fun j=>(F j).property.1.ennreal_ofReal)
      (fun i j hij t=>ENNReal.ofReal_le_ofReal (hM t hij))]
    exact iSup_le hFn
  have hN (t : ℝ) : 0≤G.val t := (physicalFreeLineUpdate_pos prior hΓ hn t).le
  have hGl : Integrable G.val := ⟨G.property.1.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hN)).mpr (hMass.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hGl,(ENNReal.ofReal_le_ofReal_iff (inv_nonneg.mpr (sub_nonneg.mpr hStrict.le))).mp ?_⟩
  exact (ofReal_integral_eq_lintegral_ofReal hGl (Eventually.of_forall hN)).trans_le hMass

/-- A true capped least fixed point exists throughout the unconditional
original high-field interval Γ≥2. Above 2 its ordinary integrated mass
is at most 1/(Γ−1)<1. No finite Fock / Feynman–Kac bridge is needed. -/
theorem physicalLineLeast_high_field_cap {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 2≤Γ) :
    Integrable (physicalLineLeast μ).val ∧ lineMass (physicalLineLeast μ)≤(Γ-1)⁻¹ := by
  have hg : 0<Γ := by linarith
  have hs : 0<Γ-1 := by linarith
  have hb : (Γ-1)⁻¹≤1 := (inv_le_one₀ hs).mpr (by linarith)
  have hAll (n : ℕ) : Integrable (physicalFreeLineIter μ n).val ∧
      lineMass (physicalFreeLineIter μ n)≤(Γ-1)⁻¹ := by
    induction n with
    | zero => exact ⟨integrable_zero _ _ _,by simpa [lineMass,physicalFreeLineIter,iterZeroBath] using inv_nonneg.mpr hs.le⟩
    | succ n ih =>
      have hM := ih.2.trans hb
      obtain ⟨hI,hU⟩ := physicalFreeLineUpdate_integrated_row_bound prior hg (physicalFreeLineIter μ n)
        ih.1 (physicalFreeLineIter_nonneg prior hg n) (hM.trans_lt (by linarith))
      exact ⟨hI,hU.trans (inv_anti₀ hs (sub_le_sub_left hM Γ))⟩
  exact physicalLineLeast_mass_cap_of_depth prior hg (inv_nonneg.mpr hs.le) hAll

/-- The actual nonnegative capped least solution is itself an original
supersolution (in fact, fixed), and the cap is strict for Γ>2. -/
theorem physical_high_field_strict_supersolution {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 2<Γ) :
    ∃ B : ColdIterBath,(∀ t,0≤B.val t) ∧ Integrable B.val ∧ lineMass B<1 ∧
      ∀ t,(physicalFreeLineUpdate μ B).val t=B.val t := by
  have hg : 0<Γ := by linarith
  obtain ⟨hi,hm⟩ := physicalLineLeast_high_field_cap prior hΓ.le
  refine ⟨physicalLineLeast μ,physicalLineLeast_nonneg prior hg,hi,hm.trans_lt ?_,
    physicalLineLeast_fixed prior hg⟩
  rw [inv_eq_one_div]
  exact (div_lt_one (by linarith : 0<Γ-1)).mpr (by linarith)

end SKCold
end
#print axioms SKCold.physicalFreeWindow_integrated_row_bound
#print axioms SKCold.physicalFreeLineUpdate_integrated_row_bound
#print axioms SKCold.physicalLineLeast_high_field_cap
#print axioms SKCold.physical_high_field_strict_supersolution
