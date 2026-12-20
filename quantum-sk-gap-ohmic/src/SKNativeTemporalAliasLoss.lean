module
public import SKNativeTemporalLossScalar
public import SKNativeActualOrderedLine

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Finset Passive Transfer Marked
open scoped ENNReal Classical BigOperators
namespace SKCold

def temporalDirection (Γ h : ℝ) (K : ℝ→ℝ) (u : ℝ) : ℝ :=
  K u*(1-Real.exp (-(4*Γ)*(|u|+2*h)))

theorem temporalDirection_meas {Γ h : ℝ} {K : ℝ→ℝ} (hK : Measurable K) :
    Measurable (temporalDirection Γ h K) :=
  hK.mul (measurable_const.sub (Real.measurable_exp.comp
    (((continuous_abs.measurable : Measurable (fun t : ℝ=>|t|)).add_const _).const_mul _)))

theorem temporalDirection_cap {Γ h : ℝ} (hΓ : 0≤Γ) (hh : 0≤h)
    {K : ℝ→ℝ} (hK : ∀ u,0≤K u) (u : ℝ) :
    0≤temporalDirection Γ h K u ∧ temporalDirection Γ h K u≤K u := by
  have he : Real.exp (-(4*Γ)*(|u|+2*h))≤1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (by linarith) (by linarith [abs_nonneg u]))
  exact ⟨mul_nonneg (hK u) (sub_nonneg.mpr he),
    mul_le_of_le_one_right (hK u) (by linarith [Real.exp_pos (-(4*Γ)*(|u|+2*h))])⟩

theorem temporalDirection_integrable {Γ h : ℝ} (hΓ : 0≤Γ) (hh : 0≤h)
    {K : ℝ→ℝ} (hm : Measurable K) (hKi : Integrable K) (hn : ∀ u,0≤K u) :
    Integrable (temporalDirection Γ h K) :=
  hKi.mono' (temporalDirection_meas hm).aestronglyMeasurable (Eventually.of_forall fun u=>by
    have h := temporalDirection_cap hΓ hh hn u
    rw [Real.norm_eq_abs,abs_of_nonneg h.1]
    exact h.2)

theorem temporalDirection_mass_limit {Γ β : ℝ} (hΓ : 0≤Γ) (hβ : 0<β)
    {K : ℝ→ℝ} (hm : Measurable K) (hI : Integrable K) (hn : ∀ u,0≤K u) :
    Tendsto (fun m=>∫ t,temporalDirection Γ (circleCellStep β m) K t) atTop
      (𝓝 (∫ t,temporalDirection Γ 0 K t)) := by
  refine tendsto_integral_of_dominated_convergence K
    (fun m=>(temporalDirection_meas hm).aestronglyMeasurable) hI
    (fun m=>Eventually.of_forall fun t=>?_) (Eventually.of_forall fun t=>?_)
  · have h := temporalDirection_cap hΓ (circleCellStep_pos hβ m).le hn t
    rw [Real.norm_eq_abs,abs_of_nonneg h.1]
    exact h.2
  · have hc : Continuous (fun h=>temporalDirection Γ h K t) := by
      unfold temporalDirection
      fun_prop
    exact (hc.tendsto 0).comp (circleCellStep_tendsto β)

private theorem aliasTag_site_error {β T : ℝ} (hβ : 0<β) (hT : T<β/2) (m : ℕ)
    (hFine : ∀ t∈Icc (-T) T,(circleCellIndex β m t).val<m+1) {t : ℝ} (ht : t∈Icc (-T) T) :
    |circleCellSite β m (circleCellTag β m t).castSucc-t|≤circleCellStep β m := by
  have ht' : t∈Icc (-β/2) (β/2) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have htag : (circleCellTag β m t).castSucc=circleCellIndex β m t := by
    apply Fin.ext
    simp [circleCellTag,circleDropTerminal,hFine t ht]
  rw [htag]
  have hw := circleCellSample_bracket hβ m ht'
  exact (abs_le.mpr ⟨by linarith [hw.1,circleCellStep_pos hβ m],by linarith [hw.2]⟩)

theorem aliasTemporalCell_le {Γ β T : ℝ} (hΓ : 0≤Γ) (hβ : 0<β) (hT : T<β/2)
    (m : ℕ) (hFine : ∀ t∈Icc (-T) T,(circleCellIndex β m t).val<m+1)
    (K : ColdIterBath) (hn : ∀ u,0≤K.val u) (i j : Fin (m+1)) :
    sampleRetardedMatrix (circleCellTag β m) T K.val i j*
      Current.timeSegmentLoss Γ (circleCellStep β m) i j≤
    sampleRetardedMatrix (circleCellTag β m) T (temporalDirection Γ (circleCellStep β m) K.val) i j := by
  let h := circleCellStep β m
  let tag := circleCellTag β m
  let D := temporalDirection Γ h K.val
  let τ := freeTime T
  let q := Current.timeSegmentLoss Γ h i j
  have hh : 0<h := circleCellStep_pos hβ m
  have hd (t : ℝ) : 0≤D t ∧ D t≤K.val t := temporalDirection_cap hΓ hh.le hn t
  have hDb (t : ℝ) : |D t|≤1 := by rw [abs_of_nonneg (hd t).1]; exact (hd t).2.trans (le_abs_self _ |>.trans (K.property.2 t))
  have hs : Measurable tag := circleCellTag_meas β m
  have hA : MeasurableSet (sampleRetardedLabel tag i j) :=
    (hs (measurableSet_singleton i)).prod (hs (measurableSet_singleton j))
  have hIk : Integrable (sampleRetardedTerm tag K.val i j) (τ.prod τ) := by
    refine (integrable_const (1:ℝ)).mono' (((K.property.1.comp (measurable_fst.sub measurable_snd)).indicator hA).aestronglyMeasurable)
      (Eventually.of_forall fun x=>?_)
    by_cases hx : x∈sampleRetardedLabel tag i j
    · simpa only [sampleRetardedTerm,indicator_of_mem hx,Real.norm_eq_abs] using K.property.2 (x.1-x.2)
    · simp [sampleRetardedTerm,indicator_of_notMem hx]
  have hId : Integrable (sampleRetardedTerm tag D i j) (τ.prod τ) := by
    refine (integrable_const (1:ℝ)).mono' ((((temporalDirection_meas K.property.1).comp
      (measurable_fst.sub measurable_snd)).indicator hA).aestronglyMeasurable) (Eventually.of_forall fun x=>?_)
    by_cases hx : x∈sampleRetardedLabel tag i j
    · simpa only [sampleRetardedTerm,indicator_of_mem hx,Real.norm_eq_abs] using hDb (x.1-x.2)
    · simp [sampleRetardedTerm,indicator_of_notMem hx]
  have hAE : ∀ᵐ x : ℝ×ℝ ∂(τ.prod τ),x.1∈Icc (-T) T ∧ x.2∈Icc (-T) T := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod measurableSet_Icc)).mpr
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=-T) (b:=T))] with u hu
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=-T) (b:=T))] with v hv
    exact ⟨hu,hv⟩
  have hPoint : ∀ᵐ x : ℝ×ℝ ∂(τ.prod τ),
      sampleRetardedTerm tag K.val i j x*q≤sampleRetardedTerm tag D i j x := by
    filter_upwards [hAE] with x hx
    by_cases htag : x∈sampleRetardedLabel tag i j
    · simp only [sampleRetardedTerm,indicator_of_mem htag]
      have h₁ := aliasTag_site_error hβ hT m hFine hx.1
      have h₂ := aliasTag_site_error hβ hT m hFine hx.2
      change tag x.1=i ∧ tag x.2=j at htag
      change |circleCellSite β m (tag x.1).castSucc-x.1|≤h at h₁
      change |circleCellSite β m (tag x.2).castSucc-x.2|≤h at h₂
      rw [htag.1] at h₁
      rw [htag.2] at h₂
      have hx₀ : circleCellSite β m i.castSucc-circleCellSite β m j.castSucc=
          h*((i.val:ℝ)-(j.val:ℝ)) := by simp only [circleCellSite,Fin.val_castSucc,h]; ring
      have hx₁ : h*|(i.val:ℝ)-(j.val:ℝ)|≤|x.1-x.2|+2*h := by
        have hx₀' : |circleCellSite β m i.castSucc-circleCellSite β m j.castSucc|=
            h*|(i.val:ℝ)-(j.val:ℝ)| := by rw [hx₀,abs_mul,abs_of_nonneg hh.le]
        rw [←hx₀']
        have he : circleCellSite β m i.castSucc-circleCellSite β m j.castSucc=
            (circleCellSite β m i.castSucc-x.1)+(x.1-x.2)-
            (circleCellSite β m j.castSucc-x.2) := by ring
        rw [he]
        have HA := abs_add_le (circleCellSite β m i.castSucc-x.1) (x.1-x.2)
        have HB := abs_sub ((circleCellSite β m i.castSucc-x.1)+(x.1-x.2))
          (circleCellSite β m j.castSucc-x.2)
        linarith
      unfold D temporalDirection q Current.timeSegmentLoss
      apply mul_le_mul_of_nonneg_left _ (hn _)
      have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx₁ (by linarith : -(4*Γ)≤0))
      linarith
    · rw [sampleRetardedTerm,indicator_of_notMem htag,sampleRetardedTerm,indicator_of_notMem htag,zero_mul]
  change ((∫ x,sampleRetardedTerm tag K.val i j x ∂(τ.prod τ))/2)*q≤
    (∫ x,sampleRetardedTerm tag D i j x ∂(τ.prod τ))/2
  rw [div_mul_eq_mul_div,←integral_mul_const]
  exact div_le_div_of_nonneg_right (integral_mono_ae (hIk.mul_const q) hId hPoint) (by norm_num)

end SKCold
end
#print axioms SKCold.temporalDirection_mass_limit
#print axioms SKCold.aliasTemporalCell_le
