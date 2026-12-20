module
public import SKColdPhysicalMinimal
public import SKColdPeriodizedLocal

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked SKCold.Winding
open scoped ENNReal Classical
namespace SKCold

def physicalCenteredCold {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (β : ℝ) (t : ℝ) : ℝ :=
  (centeredPeriod β).indicator (physicalCircleDepthSup prior hΓ β) t

theorem physicalCircleDepthSup_nonneg {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (β t : ℝ) :
    0≤physicalCircleDepthSup prior hΓ β t := by
  have h₀ : 0=(physicalCircleIterAt prior hΓ β 0).val t := by
    by_cases hβ : 0<β <;>
      simp [physicalCircleIterAt,hβ,physicalCircleIter,iterZeroBath]
  rw [h₀]
  exact le_depthSupBath (physicalCircleIterAt prior hΓ β) 0 t

theorem physicalCenteredCold_meas {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (β : ℝ) :
    Measurable (physicalCenteredCold prior hΓ β) :=
  ((depthSupBath (physicalCircleIterAt prior hΓ β)).property.1).indicator measurableSet_Ico

theorem physicalCenteredCold_nonneg {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (β t : ℝ) :
    0≤physicalCenteredCold prior hΓ β t := by
  by_cases h : t∈centeredPeriod β
  · simpa only [physicalCenteredCold,indicator_of_mem h] using
      physicalCircleDepthSup_nonneg prior hΓ β t
  · simp only [physicalCenteredCold,indicator_of_notMem h,le_refl]

theorem physicalCenteredCold_integrable {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (β : ℝ) :
    Integrable (physicalCenteredCold prior hΓ β) := by
  apply (integrable_indicator_iff (s:=centeredPeriod β) measurableSet_Ico).mpr
  have hI : IntegrableOn (fun _ : ℝ => (1:ℝ)) (centeredPeriod β) :=
    integrableOn_const measure_Ico_lt_top.ne
  apply hI.mono' ((depthSupBath (physicalCircleIterAt prior hΓ β)).property.1.aestronglyMeasurable)
  exact Eventually.of_forall fun t => by
    rw [Real.norm_eq_abs]
    exact (depthSupBath (physicalCircleIterAt prior hΓ β)).property.2 t

/-- The two source hypotheses at the integration boundary are named: the
actual canonical line identification and the analytic uncut periodized
upper. The original bounded-measurable lower and winding tail are already
theorems, not fields of this boundary. -/
def OriginalColdSqueezeInputs {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (C : ℝ → ℝ) : Prop :=
  (∀ t,physicalLineDepthSup (μ:=μ) t=C t) ∧
  (∀ β>0,∀ t∈centeredPeriod β,physicalCircleDepthSup prior hΓ β t≤periodizedBath β C t)

theorem physicalCenteredCold_tendsto {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) {C : ℝ→ℝ}
    (input : OriginalColdSqueezeInputs prior hΓ C) (hI : Integrable C) (he : Function.Even C)
    (hn : ∀ t,0≤C t) (hm : AntitoneOn C (Ici (0:ℝ))) (t : ℝ) :
    Tendsto (fun β : ℝ => physicalCenteredCold prior hΓ β t) atTop (𝓝 (C t)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let M : ℝ := ∫ x,C x
  have hM : 0≤M := integral_nonneg hn
  filter_upwards [eventually_ge_atTop (2* |t|+1),eventually_ge_atTop (2*M/ε+1),
    original_depth_sup_cold_lower prior hΓ t hε] with β hβ₁ hβ₂ hlo
  have hβ : 0<β := by linarith [abs_nonneg t]
  have ht : t∈centeredPeriod β := by
    have h : |t|<β/2 := by linarith
    exact ⟨(abs_lt.mp h).1.le,(abs_lt.mp h).2⟩
  have hU := input.2 β hβ t ht
  have hR := (periodizedBath_centered_residual hβ hI he hn hm ⟨ht.1,ht.2.le⟩).2
  have heM : M/(β/2)<ε := by
    apply (div_lt_iff₀ (half_pos hβ)).mpr
    have hstep : (2*M/ε)*ε < β*ε := mul_lt_mul_of_pos_right (by linarith only [hβ₂]) hε
    rw [div_mul_cancel₀ _ hε.ne'] at hstep
    linarith
  rw [input.1 t] at hlo
  rw [physicalCenteredCold,indicator_of_mem ht,Real.dist_eq,abs_lt]
  change periodizedBath β C t-C t≤M/(β/2) at hR
  exact ⟨by linarith,by linarith⟩

theorem physicalCenteredCold_mass_le {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) {C : ℝ→ℝ}
    (input : OriginalColdSqueezeInputs prior hΓ C) (hMeas : Measurable C)
    (hI : Integrable C) (he : Function.Even C) (hn : ∀ t,0≤C t)
    (hm : AntitoneOn C (Ici (0:ℝ))) {β : ℝ} (hβ : 0<β) :
    (∫ x,physicalCenteredCold prior hΓ β x)≤∫ x,C x := by
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hn)).mp
  rw [ofReal_integral_eq_lintegral_ofReal (physicalCenteredCold_integrable prior hΓ β)
    (Eventually.of_forall (physicalCenteredCold_nonneg prior hΓ β)),
    ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hn)]
  have hInd : (fun x => ENNReal.ofReal (physicalCenteredCold prior hΓ β x)) =
      (centeredPeriod β).indicator (fun x => ENNReal.ofReal (physicalCircleDepthSup prior hΓ β x)) := by
    funext x
    by_cases hx : x∈centeredPeriod β
    · simp only [physicalCenteredCold,indicator_of_mem hx]
    · simp only [physicalCenteredCold,indicator_of_notMem hx,ENNReal.ofReal_zero]
  rw [hInd,lintegral_indicator (s:=centeredPeriod β) measurableSet_Ico,←periodizedBath_mass_exact hβ hMeas hI he hn hm]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (show MeasurableSet (centeredPeriod β) from measurableSet_Ico)] with x hx
  exact ENNReal.ofReal_le_ofReal (input.2 β hβ x hx)

/-- Tight whole-line L¹ convergence of the actual centered circle baths.
Use the exact total mass domination and a globally dominated min clip;
this is stronger than merely obtaining a separate compact-time limit. -/
theorem physicalCenteredCold_L1 {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) {C : ℝ→ℝ}
    (input : OriginalColdSqueezeInputs prior hΓ C) (hMeas : Measurable C)
    (hI : Integrable C) (he : Function.Even C) (hn : ∀ t,0≤C t) (hm : AntitoneOn C (Ici (0:ℝ))) :
    Tendsto (fun β : ℝ => ∫ x,|physicalCenteredCold prior hΓ β x-C x|) atTop (𝓝 0) := by
  let F := physicalCenteredCold prior hΓ
  let G := fun β x => min (F β x) (C x)
  have hGn (β x : ℝ) : 0≤G β x := le_min (physicalCenteredCold_nonneg prior hΓ β x) (hn x)
  have hGm (β : ℝ) : Measurable (G β) := (physicalCenteredCold_meas prior hΓ β).min hMeas
  have hGb (β x : ℝ) : ‖G β x‖≤C x := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hGn β x)]
    exact min_le_right _ _
  have hGI (β : ℝ) : Integrable (G β) :=
    hI.mono' (hGm β).aestronglyMeasurable (Eventually.of_forall (hGb β))
  have hGl : Tendsto (fun β : ℝ => ∫ x,G β x) atTop (𝓝 (∫ x,C x)) := by
    apply tendsto_integral_filter_of_dominated_convergence C
      (Eventually.of_forall fun β => (hGm β).aestronglyMeasurable)
      (Eventually.of_forall fun β => Eventually.of_forall (hGb β)) hI
    exact Eventually.of_forall fun x => by
      simpa only [G,F,min_self] using (physicalCenteredCold_tendsto prior hΓ input hI he hn hm x).min (tendsto_const_nhds (x:=C x))
  have hE (β : ℝ) : (∫ x,|F β x-C x|)=(∫ x,F β x)+(∫ x,C x)-2*(∫ x,G β x) := by
    have hf : Integrable (F β) := physicalCenteredCold_integrable prior hΓ β
    have hp : (fun x=>|F β x-C x|)=(fun x=>F β x+C x-2*G β x) := by
      funext x
      by_cases h : F β x≤C x
      · rw [abs_of_nonpos (sub_nonpos.mpr h)]
        simp only [G,min_eq_left h]
        ring
      · have hh : C x≤F β x := (lt_of_not_ge h).le
        rw [abs_of_nonneg (sub_nonneg.mpr hh)]
        simp only [G,min_eq_right hh]
        ring
    rw [hp]
    change (∫ x, (F β+C) x-2*G β x)=_
    rw [integral_sub (hf.add hI) ((hGI β).const_mul 2)]
    change (∫ x,F β x+C x)-(∫ x,2*G β x)=_
    rw [integral_add hf hI,integral_const_mul]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h₁ : ((∫ x,C x)-ε/2)<∫ x,C x := by linarith
  filter_upwards [eventually_gt_atTop (0:ℝ),hGl (lt_mem_nhds h₁)] with β hβ hG
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun x => abs_nonneg _),hE]
  have hMass := physicalCenteredCold_mass_le prior hΓ input hMeas hI he hn hm hβ
  change (∫ x,F β x)≤∫ x,C x at hMass
  change (∫ x,C x)-ε/2 < ∫ x,G β x at hG
  linarith

end SKCold
end
#print axioms SKCold.physicalCenteredCold_tendsto
#print axioms SKCold.physicalCenteredCold_mass_le
#print axioms SKCold.physicalCenteredCold_L1
