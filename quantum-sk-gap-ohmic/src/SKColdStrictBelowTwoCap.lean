module
public import SKColdPhysicalRenewalFirstFloor
public import SKNativeThresholdEndpoints

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Finset Passive Transfer Marked
open scoped Classical ENNReal Topology BigOperators Matrix.Norms.Operator
namespace SKCold
open Current Winding

private def renewalClipBump (t : ℝ) : ℝ≥0∞ :=
  (Icc (-renewalClipLag) renewalClipLag).indicator (fun _=>ENNReal.ofReal renewalClipHeight) t

private theorem renewalClipBump_meas : Measurable renewalClipBump :=
  measurable_const.indicator measurableSet_Icc

private theorem renewalClipBump_mass {T : ℝ} (hT : (1:ℝ)/16≤T) :
    (∫⁻ t,renewalClipBump t ∂freeTime T)=ENNReal.ofReal renewalClipSaving := by
  let E := Icc (-renewalClipLag) renewalClipLag
  have hs : E⊆Icc (-T) T := by
    intro t ht
    have he : renewalClipLag≤T := by unfold renewalClipLag; linarith
    exact ⟨(neg_le_neg he).trans ht.1,ht.2.trans he⟩
  unfold renewalClipBump
  rw [lintegral_indicator measurableSet_Icc,lintegral_const,Measure.restrict_apply_univ,freeTime,
    Measure.restrict_apply measurableSet_Icc,inter_eq_left.mpr hs,Real.volume_Icc,
    ←ENNReal.ofReal_mul renewalClip_constants.2.1.le]
  congr 1
  norm_num [renewalClipLag,renewalClipHeight,renewalClipSaving]

private theorem original_alias_row_clip_bound {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ β T : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hΓ2 : Γ≤2) (hβ : 0<β)
    (hT : T<β/2) (hTw : (1:ℝ)/16≤T) (K : ColdIterBath) (hI : Integrable K.val)
    (hLOW : ∀ u,rho Γ |u|≤K.val u) (m : ℕ)
    (hFine : ∀ t∈Icc (-T) T,(circleCellIndex β m t).val<m+1)
    (hSmall : circleCellStep β m≤renewalClipLag)
    (hMargin : lineMass K<(Γ⁻¹+circleCellStep β m)⁻¹) :
    (∫⁻ t,ENNReal.ofReal (aliasGibbsPair μ β T K.val m 0 t) ∂freeTime T)+
      ENNReal.ofReal renewalClipSaving≤ENNReal.ofReal (((Γ⁻¹+circleCellStep β m)⁻¹-lineMass K)⁻¹) := by
  let h := circleCellStep β m
  let tag := circleCellTag β m
  let x : Fin (m+1)→ℝ := fun i=>circleCellSite β m i.castSucc
  let B := sampleRetardedMatrix tag T K.val
  let F := physicalOpenFreeMatrix Γ h x
  let J := physicalOpenRetardedRowMatrix h B
  let H := finiteEntryRenewal F J 1
  let g := meshFreeBond (rho Γ h)
  let Q (b : Fin (m+1)) := spinExpect (bondAction (meshSrc m) (meshDst m) (openMatrixJ g B))
    (endpointParity (tag 0) b)
  let M (t : ℝ) := ENNReal.ofReal (aliasGibbsPair μ β T K.val m 0 t)
  let N (t : ℝ) := ENNReal.ofReal (H (tag 0) (tag t)/h)
  have hh : 0<h := circleCellStep_pos hβ m
  have hg : 0≤g := meshFreeBond_nonneg (rho_range hΓ hh).1 (rho_range hΓ hh).2
  have hn (u : ℝ) : 0≤K.val u := (Real.exp_pos _).le.trans (hLOW u)
  have hc : 0≤lineMass K := integral_nonneg hn
  have ht : Measurable tag := circleCellTag_meas β m
  have hx : regular h x := by
    intro i j
    simp only [x,circleCellSite,Fin.val_castSucc,h]
    ring
  have hB (i j : Fin (m+1)) : 0≤B i j := sampleRetardedMatrix_nonneg tag T hn i j
  have hQ (b : Fin (m+1)) : 0≤Q b := original_open_array_pair_nonneg hg hB _ _
  have hM (t : ℝ) : M t=ENNReal.ofReal (Q (tag t)) := by
    unfold M
    rw [aliasGibbsPair_open μ prior hΓ hβ T m K.property.1 zero_le_one K.property.2 0 t]
  have hTag (b : Fin (m+1)) : physicalTagTime tag T b univ≤ENNReal.ofReal h :=
    circleCellTagTime_le_step hβ hT hFine b
  have hRows (a : Fin (m+1)) : (∑ b : Fin (m+1),(B a b+B b a)/h)≤lineMass K :=
    sampleRetardedMatrix_combined_row_le ht T hh K.property.1 hI zero_le_one K.property.2 hn hTag a
  obtain ⟨hDom,hRow,hFirst⟩ := original_open_array_entry_renewal_bound prior hΓ hh hc hMargin hx B hB hRows
  have hD (b : Fin (m+1)) : h*Q b≤min h (H (tag 0) b) := hDom (tag 0) b
  have hH0 (b : Fin (m+1)) : 0≤H (tag 0) b := (mul_nonneg hh.le (hQ b)).trans ((hD b).trans (min_le_right _ _))
  have hCut (t : ℝ) : M t+renewalClipBump t≤N t := by
    rw [hM]
    by_cases ht' : |t|≤renewalClipLag
    · have hG : Q (tag t)≤1 := by
        apply (mul_le_mul_iff_right₀ hh).mp
        simpa only [one_mul,mul_comm] using (hD (tag t)).trans (min_le_left _ _)
      have hNF : h*(1+renewalClipHeight)≤H (tag 0) (tag t) :=
        (physical_open_array_first_floor hΓ hΓ2 hβ hT hTw hFine hSmall ht' K hLOW).trans (hFirst _ _)
      have hH : 1+renewalClipHeight≤H (tag 0) (tag t)/h :=
        (le_div_iff₀ hh).mpr (by simpa only [mul_comm] using hNF)
      have hTime : t∈Icc (-renewalClipLag) renewalClipLag := abs_le.mp ht'
      rw [renewalClipBump,indicator_of_mem hTime,
        ←ENNReal.ofReal_add (hQ _) renewalClip_constants.2.1.le]
      exact ENNReal.ofReal_le_ofReal ((add_le_add hG (le_rfl : renewalClipHeight≤renewalClipHeight)).trans hH)
    · have hTime : t∉Icc (-renewalClipLag) renewalClipLag := fun e=>ht' (abs_le.mpr e)
      rw [renewalClipBump,indicator_of_notMem hTime,add_zero]
      apply ENNReal.ofReal_le_ofReal
      exact (le_div_iff₀ hh).mpr (by simpa only [mul_comm] using (hD (tag t)).trans (min_le_right _ _))
  have hNm : Measurable N := by
    change Measurable ((fun b : Fin (m+1)=>ENNReal.ofReal (H (tag 0) b/h))∘tag)
    exact Measurable.of_discrete.comp ht
  have hPart (b : Fin (m+1)) :
      (∫⁻ t,N t ∂physicalTagTime tag T b)=ENNReal.ofReal (H (tag 0) b/h)*physicalTagTime tag T b univ := by
    rw [←lintegral_const (μ:=physicalTagTime tag T b) (ENNReal.ofReal (H (tag 0) b/h))]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=freeTime T) (ht (measurableSet_singleton b))] with t ht'
    have hb : tag t=b := ht'
    simp only [N,hb]
  have hIntN : (∫⁻ t,N t ∂freeTime T)≤ENNReal.ofReal (((Γ⁻¹+h)⁻¹-lineMass K)⁻¹) := by
    rw [←physicalTagTime_lintegral_sum ht T hNm]
    calc
      _ = ∑ b : Fin (m+1),ENNReal.ofReal (H (tag 0) b/h)*physicalTagTime tag T b univ :=
        Finset.sum_congr rfl (fun b _=>hPart b)
      _ ≤ ∑ b : Fin (m+1),ENNReal.ofReal (H (tag 0) b/h)*ENNReal.ofReal h := by
        exact Finset.sum_le_sum fun b _=>mul_le_mul_of_nonneg_left (hTag b) zero_le
      _ = ENNReal.ofReal (∑ b : Fin (m+1),H (tag 0) b) := by
        rw [ENNReal.ofReal_sum_of_nonneg (f:=fun b=>H (tag 0) b) (fun b _=>hH0 b)]
        apply Finset.sum_congr rfl
        intro b _
        rw [←ENNReal.ofReal_mul (div_nonneg (hH0 b) hh.le),div_mul_cancel₀ _ hh.ne']
      _ ≤ _ := ENNReal.ofReal_le_ofReal (hRow _)
  change (∫⁻ t,M t ∂freeTime T)+ENNReal.ofReal renewalClipSaving≤_
  rw [←renewalClipBump_mass hTw,←lintegral_add_right M renewalClipBump_meas]
  exact (lintegral_mono hCut).trans hIntN

/-- Uniform explicit loss against the true ordinary renewal overestimate.
This estimate consumes the literal K≥free row and the true covariance cap,
not any frequency regularity or enhanced static current row. -/
theorem physicalFreeWindow_integrated_row_strict {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ T : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hΓ2 : Γ≤2) (hTw : (1:ℝ)/16≤T)
    (K : ColdIterBath) (hI : Integrable K.val) (hLOW : ∀ t,rho Γ |t|≤K.val t)
    (hStrict : lineMass K<Γ) :
    (∫⁻ t,ENNReal.ofReal (freeResponse μ T K.val (fun y=>signP y 0*signP y t)) ∂freeTime T)+
      ENNReal.ofReal renewalClipSaving≤ENNReal.ofReal ((Γ-lineMass K)⁻¹) := by
  let β := 2*(T+1)
  let χ := lineMass K
  let A (m : ℕ) (t : ℝ) := ENNReal.ofReal (aliasGibbsPair μ β T K.val m 0 t)
  let B (m : ℕ) := ENNReal.ofReal (((Γ⁻¹+circleCellStep β m)⁻¹-χ)⁻¹)
  let C (t : ℝ) := ENNReal.ofReal (freeResponse μ T K.val (fun y=>signP y 0*signP y t))
  have hβ : 0<β := by dsimp [β]; linarith
  have hT : T<β/2 := by dsimp [β]; linarith
  have hzero : (0:ℝ)∈Icc (-T) T := ⟨by linarith,by linarith⟩
  have hΓi : Tendsto (fun m=>(Γ⁻¹+circleCellStep β m)⁻¹) atTop (𝓝 Γ) := by
    simpa only [add_zero,inv_inv] using
      ((circleCellStep_tendsto β).const_add (Γ⁻¹)).inv₀ (by simp [hΓ.ne'])
  have hB : Tendsto B atTop (𝓝 (ENNReal.ofReal ((Γ-χ)⁻¹))) :=
    ENNReal.tendsto_ofReal ((hΓi.sub_const χ).inv₀ (sub_pos.mpr hStrict).ne')
  have hU : ∀ᶠ m in atTop,(∫⁻ t,A m t+renewalClipBump t ∂freeTime T)≤B m := by
    filter_upwards [circleCellInterior_not_terminal hβ hT,
      (circleCellStep_tendsto β).eventually (gt_mem_nhds renewalClip_constants.1),
      hΓi.eventually (lt_mem_nhds hStrict)] with m hF hS hM
    rw [lintegral_add_right (A m) renewalClipBump_meas,renewalClipBump_mass hTw]
    exact original_alias_row_clip_bound prior hΓ hΓ2 hβ hT hTw K hI hLOW m hF hS.le hM
  have hA (m : ℕ) : Measurable (fun t=>A m t+renewalClipBump t) := by
    apply Measurable.add _ renewalClipBump_meas
    let Q (b : Fin (m+1)) := ENNReal.ofReal (spinExpect (bondAction (meshSrc m) (meshDst m)
      (openMatrixJ (meshFreeBond (rho Γ (circleCellStep β m)))
        (sampleRetardedMatrix (circleCellTag β m) T K.val))) (endpointParity (circleCellTag β m 0) b))
    have hEq : A m=Q∘circleCellTag β m := by
      funext t
      unfold A Q
      simp only [Function.comp_apply]
      rw [aliasGibbsPair_open μ prior hΓ hβ T m K.property.1 zero_le_one K.property.2 0 t]
    rw [hEq]
    exact Measurable.of_discrete.comp (circleCellTag_meas β m)
  have hLim : ∀ᵐ t ∂freeTime T,
      Tendsto (fun m=>A m t+renewalClipBump t) atTop (𝓝 (C t+renewalClipBump t)) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(-T)) (b:=T))] with t ht
    exact (ENNReal.tendsto_ofReal (aliasGibbsPair_open_limit (μ:=μ) hβ hT hzero ht K.property.1 K.property.2)).add
      tendsto_const_nhds
  change (∫⁻ t,C t ∂freeTime T)+ENNReal.ofReal renewalClipSaving≤_
  rw [←renewalClipBump_mass hTw,←lintegral_add_right C renewalClipBump_meas]
  calc
    _ = ∫⁻ t,liminf (fun m=>A m t+renewalClipBump t) atTop ∂freeTime T := lintegral_congr_ae (hLim.mono fun _ h=>h.liminf_eq.symm)
    _ ≤ liminf (fun m=>∫⁻ t,A m t+renewalClipBump t ∂freeTime T) atTop := lintegral_liminf_le hA
    _ ≤ liminf B atTop := liminf_le_liminf hU
    _ = _ := hB.liminf_eq

/-- Uniform strict physical open-line mass bound after cofinal window
monotone convergence. This is the same original update as the already
verified unenhanced bound, with the positive retained deficit at the root. -/
theorem physicalFreeLineUpdate_integrated_row_strict {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hΓ2 : Γ≤2) (K : ColdIterBath) (hI : Integrable K.val)
    (hLOW : ∀ t,rho Γ |t|≤K.val t) (hStrict : lineMass K<Γ) :
    Integrable (physicalFreeLineUpdate μ K).val ∧
      lineMass (physicalFreeLineUpdate μ K)+renewalClipSaving≤(Γ-lineMass K)⁻¹ := by
  let G := physicalFreeLineUpdate μ K
  let F (T : ℕ) : ColdIterBath := ⟨containedFreeWindowResponse μ K (T+1),
    containedFreeWindowResponse_meas K _,containedFreeWindowResponse_abs K _⟩
  have hn (t : ℝ) : 0≤K.val t := (Real.exp_pos _).le.trans (hLOW t)
  have hM (t : ℝ) : Monotone (fun T=> (F T).val t) := by
    intro T U hTU
    by_cases ht : |t|<((T+1:ℕ):ℝ)
    · have hTU' : ((T+1:ℕ):ℝ)≤((U+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ hTU
      have hu := ht.trans_le hTU'
      change containedFreeWindowResponse μ K (T+1) t≤containedFreeWindowResponse μ K (U+1) t
      rw [containedFreeWindowResponse,containedFreeWindowResponse,if_pos ht,if_pos hu]
      exact containingWindow_pair_size_mono prior hΓ hTU'
        ⟨neg_nonpos.mpr (Nat.cast_nonneg _),Nat.cast_nonneg _⟩ (abs_le.mp ht.le) hn
    · change containedFreeWindowResponse μ K (T+1) t≤containedFreeWindowResponse μ K (U+1) t
      rw [containedFreeWindowResponse,if_neg ht]
      exact (abs_le.mp (containedFreeWindowResponse_abs K _ t)).1
  have hSame : depthSupBath F=G := by
    apply Subtype.ext
    funext t
    change (⨆ T : ℕ,containedFreeWindowResponse μ K (T+1) t)=
      (⨆ T : ℕ,containedFreeWindowResponse μ K T t)
    have hBd : BddAbove (range fun T : ℕ=>containedFreeWindowResponse μ K T t) := by
      refine ⟨1,?_⟩; rintro _ ⟨T,rfl⟩; exact (abs_le.mp (containedFreeWindowResponse_abs K T t)).2
    have hF := pointRange_bdd F t
    apply le_antisymm
    · exact ciSup_le (fun T=>le_ciSup hBd (T+1))
    · apply ciSup_le
      intro T
      cases T with
      | zero =>
        have hz : ¬|t|<((0:ℕ):ℝ) := by simp
        rw [containedFreeWindowResponse,if_neg hz]
        exact (abs_le.mp (containedFreeWindowResponse_abs K 1 t)).1.trans (le_ciSup hF 0)
      | succ T => exact le_ciSup hF T
  have hG (t : ℝ) : ENNReal.ofReal (G.val t)=⨆ T : ℕ,ENNReal.ofReal ((F T).val t) := by
    rw [←hSame]
    exact tendsto_nhds_unique (ENNReal.tendsto_ofReal (depthSupBath_tendsto F t (hM t)))
      (tendsto_atTop_iSup (fun _ _ h=>ENNReal.ofReal_le_ofReal (hM t h)))
  have hFn (T : ℕ) : (∫⁻ t,ENNReal.ofReal ((F T).val t))+ENNReal.ofReal renewalClipSaving≤
      ENNReal.ofReal ((Γ-lineMass K)⁻¹) := by
    let R : ℝ := ((T+1:ℕ):ℝ)
    let A := {t : ℝ | |t|<R}
    have hR : (1:ℝ)/16≤R := by
      dsimp [R]
      push_cast
      linarith [Nat.cast_nonneg (α:=ℝ) T]
    have hA : MeasurableSet A := measurableSet_lt (by fun_prop : Measurable (fun t : ℝ=>|t|)) measurable_const
    let f (t : ℝ) := ENNReal.ofReal (freeResponse μ R K.val (fun y=>signP y 0*signP y t))
    have hCon : ∀ t, ENNReal.ofReal ((F T).val t)=A.indicator f t := by
      intro t
      change ENNReal.ofReal (containedFreeWindowResponse μ K (T+1) t)=A.indicator f t
      by_cases h : t∈A
      · exact (congrArg ENNReal.ofReal (if_pos h)).trans (indicator_of_mem h f).symm
      · exact (congrArg ENNReal.ofReal (if_neg h)).trans
          ((ENNReal.ofReal_eq_zero.mpr (by norm_num)).trans (indicator_of_notMem h f).symm)
    simp_rw [hCon]
    rw [lintegral_indicator hA]
    calc
      _ ≤ (∫⁻ t in Icc (-R) R,f t)+ENNReal.ofReal renewalClipSaving :=
        add_le_add (lintegral_mono_set (s:=A) (t:=Icc (-R) R)
          (fun t ht=>abs_le.mp (le_of_lt ht))) le_rfl
      _ ≤ _ := physicalFreeWindow_integrated_row_strict prior hΓ hΓ2 hR K hI hLOW hStrict
  have hMass : (∫⁻ t,ENNReal.ofReal (G.val t))+ENNReal.ofReal renewalClipSaving≤
      ENNReal.ofReal ((Γ-lineMass K)⁻¹) := by
    simp_rw [hG]
    rw [lintegral_iSup (fun j=>(F j).property.1.ennreal_ofReal)
      (fun i j hij t=>ENNReal.ofReal_le_ofReal (hM t hij)),ENNReal.iSup_add]
    exact iSup_le hFn
  have hN (t : ℝ) : 0≤G.val t := (physicalFreeLineUpdate_pos prior hΓ hn t).le
  have hGl := (physicalFreeLineUpdate_integrated_row_bound prior hΓ K hI hn hStrict).1
  refine ⟨hGl,(ENNReal.ofReal_le_ofReal_iff (inv_nonneg.mpr (sub_nonneg.mpr hStrict.le))).mp ?_⟩
  change ENNReal.ofReal ((∫ t,G.val t)+renewalClipSaving)≤_
  rw [ENNReal.ofReal_add (integral_nonneg hN) renewalClip_constants.2.2.1.le]
  exact (add_le_add (ofReal_integral_eq_lintegral_ofReal hGl (Eventually.of_forall hN)).le le_rfl).trans hMass

/-- A concrete rate strictly below two. No claim about 1.9 or the sharp
physical transition is required for this direct argument. -/
def explicitStrictBelowTwoRate : ℝ := 2-renewalClipSaving/4

theorem explicitStrictBelowTwoRate_bounds : 1<explicitStrictBelowTwoRate ∧ explicitStrictBelowTwoRate<2 := by
  norm_num [explicitStrictBelowTwoRate,renewalClipSaving]

theorem original_physical_strict_cap_below_two {μ : Measure PathP} [IsProbabilityMeasure μ]
    (prior : RateP explicitStrictBelowTwoRate μ) :
    Integrable (physicalLineLeast μ).val ∧ lineMass (physicalLineLeast μ)≤1-renewalClipSaving/2 := by
  let Γ := explicitStrictBelowTwoRate
  let c := 1-renewalClipSaving/2
  have hΓ : 0<Γ := zero_lt_one.trans explicitStrictBelowTwoRate_bounds.1
  have hΓ2 : Γ≤2 := explicitStrictBelowTwoRate_bounds.2.le
  have hΓ1 : 1<Γ := explicitStrictBelowTwoRate_bounds.1
  have hc0 : 0≤c := by norm_num [c,renewalClipSaving]
  have hc1 : c≤1 := by norm_num [c,renewalClipSaving]
  have hcF : 1/Γ≤c := by norm_num [Γ,c,explicitStrictBelowTwoRate,renewalClipSaving]
  have hcU : (Γ-1)⁻¹-renewalClipSaving≤c := by norm_num [Γ,c,explicitStrictBelowTwoRate,renewalClipSaving]
  have hF : physicalFreeLineIter μ 1=ordinaryFreeLine Γ hΓ := physicalFreeLineUpdate_zero prior hΓ
  have hMass (n : ℕ) : Integrable (physicalFreeLineIter μ (n+1)).val ∧
      lineMass (physicalFreeLineIter μ (n+1))≤c := by
    induction n with
    | zero => rw [Nat.zero_add,hF]; exact ⟨(ordinaryFreeLine_mass hΓ).1,(ordinaryFreeLine_mass hΓ).2.trans_le hcF⟩
    | succ n ih =>
      let K := physicalFreeLineIter μ (n+1)
      have hLow (t : ℝ) : rho Γ |t|≤K.val t := by
        have hh := physicalFreeLineIter_mono prior hΓ t (show 1≤n+1 by omega)
        change (physicalFreeLineIter μ 1).val t≤(physicalFreeLineIter μ (n+1)).val t at hh
        rw [hF] at hh
        exact hh
      have hK := ih.2.trans hc1
      obtain ⟨hi,hm⟩ := physicalFreeLineUpdate_integrated_row_strict prior hΓ hΓ2 K ih.1 hLow (hK.trans_lt hΓ1)
      have hR := hm.trans (inv_anti₀ (sub_pos.mpr hΓ1) (sub_le_sub_left hK Γ))
      exact ⟨hi,(le_sub_iff_add_le.mpr hR).trans hcU⟩
  apply physicalLineLeast_mass_cap_of_depth prior hΓ hc0
  intro n
  cases n with
  | zero => exact ⟨integrable_zero _ _ _,by simpa [lineMass,physicalFreeLineIter,iterZeroBath] using hc0⟩
  | succ n => exact hMass n

end SKCold
end
#print axioms SKCold.physicalFreeWindow_integrated_row_strict
#print axioms SKCold.physicalFreeLineUpdate_integrated_row_strict
#print axioms SKCold.explicitStrictBelowTwoRate_bounds
#print axioms SKCold.original_physical_strict_cap_below_two
