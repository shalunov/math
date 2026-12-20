module
public import SKNativeTemporalAliasLoss
public import SKNativeTemporalOpenArrayRow

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Finset Passive Transfer Marked
open scoped ENNReal Classical BigOperators
namespace SKCold
open Current

private theorem aliasTemporalOpenRow_integral_le {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ β T χ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β) (hT : T<β/2)
    (K : ColdIterBath) (hI : Integrable K.val) (hn : ∀ t,0≤K.val t)
    (m : ℕ) (hχ : χ=∫ u,temporalDirection Γ (circleCellStep β m) K.val u)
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
  let D := temporalDirection Γ δ K.val
  have hd (u : ℝ) : 0≤D u ∧ D u≤K.val u := temporalDirection_cap hΓ.le hh.le hn u
  have hm : Measurable D := temporalDirection_meas K.property.1
  have hDI : Integrable D := temporalDirection_integrable hΓ.le hh.le K.property.1 hI hn
  have hDb (u : ℝ) : |D u|≤1 := by
    rw [abs_of_nonneg (hd u).1]
    exact (hd u).2.trans ((abs_le.mp (K.property.2 u)).2)
  have hc : 0≤χ := hχ.symm ▸ integral_nonneg (fun u=>(hd u).1)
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
  have hRows (a : Fin (m+1)) :
      (∑ b : Fin (m+1),(B a b*timeSegmentLoss Γ δ a b+B b a*timeSegmentLoss Γ δ b a)/δ)≤χ := by
    rw [hχ]
    apply le_trans _ (sampleRetardedMatrix_combined_row_le ht T hh hm hDI zero_le_one hDb (fun u=>(hd u).1) hTag a)
    apply Finset.sum_le_sum
    intro b _
    exact div_le_div_of_nonneg_right (add_le_add
      (aliasTemporalCell_le hΓ.le hβ hT m hFine K hn a b)
      (aliasTemporalCell_le hΓ.le hβ hT m hFine K hn b a)) hh.le
  have hInt : (∑ b : Fin (m+1),δ*Q b)≤((Γ⁻¹+δ)⁻¹-χ)⁻¹ :=
    actual_temporal_open_array_integrated_row_cap prior hΓ hh hc hM hx B hB hRows (tag s)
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

/-- The actual temporal-enhanced continuum row, with no periodic
Gibbs uniqueness premise and no restriction to an even spectral cone. -/
theorem physicalFreeWindow_temporal_row_bound {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ T s : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hs : s∈Icc (-T) T)
    (K : ColdIterBath) (hI : Integrable K.val) (hn : ∀ t,0≤K.val t)
    (hStrict : lineMass K<Γ) :
    (∫⁻ t,ENNReal.ofReal (freeResponse μ T K.val (fun y=>signP y s*signP y t)) ∂freeTime T)≤
      ENNReal.ofReal ((Γ-(∫ t,temporalDirection Γ 0 K.val t))⁻¹) := by
  let β := 2*(T+1)
  let χ (m : ℕ) := ∫ t,temporalDirection Γ (circleCellStep β m) K.val t
  let d := ∫ t,temporalDirection Γ 0 K.val t
  let A (m : ℕ) (t : ℝ) := ENNReal.ofReal (aliasGibbsPair μ β T K.val m s t)
  let B (m : ℕ) := ENNReal.ofReal (((Γ⁻¹+circleCellStep β m)⁻¹-χ m)⁻¹)
  have hT0 : 0≤T := by linarith [hs.1,hs.2]
  have hβ : 0<β := by dsimp [β]; linarith
  have hT : T<β/2 := by dsimp [β]; linarith
  have hΓi : Tendsto (fun m=>(Γ⁻¹+circleCellStep β m)⁻¹) atTop (𝓝 Γ) := by
    simpa only [add_zero,inv_inv] using
      ((circleCellStep_tendsto β).const_add (Γ⁻¹)).inv₀ (by simp [hΓ.ne'])
  have hdI := temporalDirection_integrable hΓ.le (le_refl (0:ℝ)) K.property.1 hI hn
  have hd : d<Γ := (integral_mono hdI hI fun t=>(temporalDirection_cap hΓ.le (le_refl (0:ℝ)) hn t).2).trans_lt hStrict
  have hχ : Tendsto χ atTop (𝓝 d) := temporalDirection_mass_limit hΓ.le hβ K.property.1 hI hn
  have hD := hΓi.sub hχ
  have hB : Tendsto B atTop (𝓝 (ENNReal.ofReal ((Γ-d)⁻¹))) :=
    ENNReal.tendsto_ofReal (hD.inv₀ (sub_pos.mpr hd).ne')
  have hU : ∀ᶠ m in atTop,(∫⁻ t,A m t ∂freeTime T)≤B m := by
    filter_upwards [circleCellInterior_not_terminal hβ hT,hD.eventually (lt_mem_nhds (sub_pos.mpr hd))] with m hF hM
    exact aliasTemporalOpenRow_integral_le prior hΓ hβ hT K hI hn m rfl hF (sub_pos.mp hM) s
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

theorem original_enhanced_line_inverse {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 1<Γ) : EnhancedLineInverse μ Γ := by
  intro K hn hI hCap
  have hg : 0<Γ := zero_lt_one.trans hΓ
  have hStrict := hCap.trans_lt hΓ
  let d := ∫ t,temporalDirection Γ 0 K.val t
  let G := physicalFreeLineUpdate μ K
  have hG := (physicalFreeLineUpdate_integrated_row_bound prior hg K hI hn hStrict).1
  have hd0 := temporalDirection_integrable hg.le (le_refl (0:ℝ)) K.property.1 hI hn
  have hd : d<Γ := (integral_mono hd0 hI fun t=>
    (temporalDirection_cap hg.le (le_refl (0:ℝ)) hn t).2).trans_lt hStrict
  have hR (T : ℕ) : (∫ t,orderedWindowPair μ T K 0 t ∂freeTime T)≤(Γ-d)⁻¹ := by
    have h0 : (0:ℝ)∈Icc (-(T:ℝ)) (T:ℝ) := ⟨neg_nonpos.mpr (Nat.cast_nonneg T),Nat.cast_nonneg T⟩
    have h := physicalFreeWindow_temporal_row_bound prior hg h0 K hI hn hStrict
    have hI' : Integrable (orderedWindowPair μ T K 0) (freeTime T) := by
      refine (integrable_const (1:ℝ)).mono' (orderedWindowPair_left_meas T K 0).aestronglyMeasurable
        (Eventually.of_forall fun t=>?_)
      rw [Real.norm_eq_abs]
      exact orderedWindowPair_abs_le_one T K 0 t
    have hN : ∀ᵐ t ∂freeTime T,0≤orderedWindowPair μ T K 0 t := by
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=-(T:ℝ)) (b:=(T:ℝ)))] with t ht
      exact orderedWindowPair_nonneg prior hg K hn h0 ht
    apply (ENNReal.ofReal_le_ofReal_iff (inv_nonneg.mpr (sub_pos.mpr hd).le)).mp
    rw [ofReal_integral_eq_lintegral_ofReal hI' hN]
    exact h
  have hUpper : lineMass G≤(Γ-d)⁻¹ := le_of_tendsto_of_tendsto'
    (physical_open_mass_tendsto prior hg K hn hG) tendsto_const_nhds hR
  have hPos : 0<lineMass G := by
    have hMin := lineMass_mono (ordinaryFreeLine_mass hg).1 hG
      (physicalFreeLineUpdate_ge_free prior hg hn)
    rw [(ordinaryFreeLine_mass hg).2] at hMin
    exact (div_pos zero_lt_one hg).trans_le hMin
  have hB : Γ-d≤(lineMass G)⁻¹ := by
    have h := (inv_anti₀ hPos hUpper)
    simpa only [inv_inv] using h
  have hI' : Integrable (fun t=>K.val t*Real.exp (-(4*Γ)*|t|)) :=
    hI.mono' (K.property.1.mul (Real.measurable_exp.comp ((continuous_abs.measurable : Measurable (fun t : ℝ=>|t|)).const_mul _))).aestronglyMeasurable
      (Eventually.of_forall fun t=>by
        rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hn t) (Real.exp_pos _).le)]
        exact mul_le_of_le_one_right (hn t) (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _))))
  have hd' : d=lineMass K-(∫ t,K.val t*Real.exp (-(4*Γ)*|t|)) := by
    unfold d temporalDirection lineMass
    simp only [mul_zero,add_zero,mul_sub,mul_one]
    rw [integral_sub hI hI']
  refine ⟨hG,?_⟩
  rw [hd'] at hB
  (convert hB using 1; ring)

end SKCold
end
#print axioms SKCold.physicalFreeWindow_temporal_row_bound
#print axioms SKCold.original_enhanced_line_inverse
