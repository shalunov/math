module
public import SKNativeThresholdScaleCore

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped ENNReal Classical
namespace SKCold

theorem rateFamily_freeWindow_dilate_eq
    {μ₁ μ₂ : Measure PathP} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {r a T u v : ℝ} (prior₁ : RateP r μ₁) (prior₂ : RateP (a*r) μ₂)
    (hr : 0<r) (ha : 1≤a) (hu : u∈Icc (-T) T) (hv : v∈Icc (-T) T)
    {K : ColdIterBath} (hn : ∀ t,0≤K.val t) :
    let b := a⁻¹*a⁻¹
    let hb : b∈Icc (0:ℝ) 1 := ⟨by dsimp [b]; positivity,
      mul_le_one₀ (inv_le_one_of_one_le₀ ha) (inv_nonneg.mpr (zero_le_one.trans ha))
        (inv_le_one_of_one_le₀ ha)⟩
    freeResponse μ₂ T (coldDilate a K).val (fun y=>signP y u*signP y v)=
      freeResponse μ₁ (a*T) (colderScale b hb K).val (fun y=>signP y (a*u)*signP y (a*v)) := by
  intro b hb
  have ha0 := zero_lt_one.trans_le ha
  let ν := Measure.map (DilateTape ha0) μ₁
  let : IsProbabilityMeasure ν := ((Measure.isProbabilityMeasure_map_iff (DilateTape_meas ha0).aemeasurable).2 inferInstance)
  have hν := rate_map_dilateTape ha0 prior₁
  have hnn (t : ℝ) : 0≤(coldDilate a K).val t := hn (a*t)
  have hCross := le_antisymm
    (physicalFreeWindow_pair_antitone_rate hν prior₂ (mul_pos ha0 hr) le_rfl hu hv hnn)
    (physicalFreeWindow_pair_antitone_rate prior₂ hν (mul_pos ha0 hr) le_rfl hu hv hnn)
  refine hCross.trans ?_
  let K₁ := coldDilate a K
  let K₂ := colderScale b hb K
  have hw (y : PathP) :
      freeWeight T K₁.val (DilateTape ha0 y)=freeWeight (a*T) K₂.val y :=
    congrArg Real.exp (freeAction_exact_scale ha0 ha T K y)
  have hf : Measurable (freeWeight T K₁.val) :=
    Real.measurable_exp.comp (freeAction_meas K₁.property.1 T)
  have hg : Measurable (fun y : PathP=>signP y u*signP y v) := (signCoordP u).mul (signCoordP v)
  have hden : (∫ y,freeWeight T K₁.val y ∂ν)=∫ y,freeWeight (a*T) K₂.val y ∂μ₁ := by
    change (∫ y,freeWeight T K₁.val y ∂Measure.map (DilateTape ha0) μ₁)=_
    rw [integral_map (DilateTape_meas ha0).aemeasurable hf.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall hw)
  have hnum : (∫ y,freeWeight T K₁.val y*(signP y u*signP y v) ∂ν)=
      ∫ y,freeWeight (a*T) K₂.val y*(signP y (a*u)*signP y (a*v)) ∂μ₁ := by
    change (∫ y,(freeWeight T K₁.val * (fun z : PathP=>signP z u*signP z v)) y
      ∂Measure.map (DilateTape ha0) μ₁)=_
    rw [integral_map (DilateTape_meas ha0).aemeasurable (hf.mul hg).aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun y=>congrArg
      (fun w=>w*(signP y (a*u)*signP y (a*v))) (hw y))
  unfold freeResponse ratioP
  exact congrArg₂ (· / ·) hnum hden

end SKCold
end
#print axioms SKCold.rateFamily_freeWindow_dilate_eq
