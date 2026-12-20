module
public import SKColdPhysicalColdSqueeze
public import SKColdCyclicContinuousBath

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked SKCold.Current SKCold.Winding
open scoped Classical
namespace SKCold

theorem physicalLoopWindow_pair_mono_bounded (μ : Measure PathP) [IsProbabilityMeasure μ]
    {Γ β s t : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β)
    (hs : s∈Icc (-(β/2)) (β/2)) (ht : t∈Icc (-(β/2)) (β/2))
    {K L : ℝ → ℝ} {B C : ℝ} (hK : Measurable K) (hL : Measurable L)
    (hB : 0≤B) (hC : 0≤C) (hKb : ∀ x,|K x|≤B) (hLb : ∀ x,|L x|≤C)
    (hKn : ∀ x,0≤K x) (hKL : ∀ x,K x≤L x) :
    freeResponse (physicalLoopPrior μ β) (β/2) K (fun y => signP y s*signP y t)≤
    freeResponse (physicalLoopPrior μ β) (β/2) L (fun y => signP y s*signP y t) := by
  apply le_of_tendsto_of_tendsto'
    (aliasGibbsPair_closed_limit μ prior hΓ hβ hs ht hK hKb)
    (aliasGibbsPair_closed_limit μ prior hΓ hβ hs ht hL hLb)
  intro m
  rw [aliasGibbsPair_closed μ prior hΓ hβ (β/2) m hK hB hKb,
    aliasGibbsPair_closed μ prior hΓ hβ (β/2) m hL hC hLb]
  apply originalSpin_expect_boundary_delete
  · intro e
    cases e with
    | inl i => exact (meshFreeBond_nonneg (rho_range hΓ (circleCellStep_pos hβ m)).1
        (rho_range hΓ (circleCellStep_pos hβ m)).2)
    | inr i => exact sampleRetardedMatrix_nonneg _ _ hKn i.1 i.2
  · intro e
    cases e with
    | inl i => exact le_rfl
    | inr i =>
      exact sampleRetardedMatrix_mono (circleCellTag_meas β m) le_rfl hK hL
        hB hC hKb hLb hKn hKL i.1 i.2


theorem periodizedBath_centered (β : ℝ) (K : ℝ→ℝ) (u : ℝ) :
    periodizedBath β K (centeredPhysicalLag β u)=periodizedBath β K u := by
  unfold centeredPhysicalLag
  rw [show u-β*(⌊u/β+1/2⌋:ℤ)=u+(((-⌊u/β+1/2⌋:ℤ):ℝ))*β from by push_cast; ring]
  exact periodizedBath_add_integer β K u _

/-- The actual weighted cover with the periodized canonical bath is enough
for the physical circle least fixed-point upper. The only input called a
cover below is the literal normalized continuum circle covariance; no fixed
circle existence, susceptibility, selected SK, or cold limit given. -/
theorem physicalCircleDepthSup_upper_from_uncut {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ β : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β) {C : ColdIterBath}
    (hI : Integrable C.val) (he : Function.Even C.val) (hn : ∀ t,0≤C.val t)
    (hm : AntitoneOn C.val (Ici (0:ℝ)))
    (hP : Measurable (periodizedBath β C.val))
    (cover : ∀ u∈Icc (-(β/2)) (β/2),
      freeResponse (physicalLoopPrior μ β) (β/2) (periodizedBath β C.val)
        (fun y => signP y 0*signP y u)≤periodizedBath β C.val u) :
    ∀ t,physicalCircleDepthSup prior hΓ β t≤periodizedBath β C.val t := by
  let P := periodizedBath β C.val
  let B : ℝ := 1+(∫ x,C.val x)/(β/2)
  have hB : 0≤B := add_nonneg zero_le_one (div_nonneg (integral_nonneg hn) (half_pos hβ).le)
  have hPn (t : ℝ) : 0≤P t := tsum_nonneg (fun _ => hn _)
  have hPb (t : ℝ) : |P t|≤B := by
    have hc := (periodizedBath_centered_residual hβ hI he hn hm (centeredPhysicalLag_mem hβ t)).2
    have hCt := (abs_le.mp (C.property.2 (centeredPhysicalLag β t))).2
    rw [abs_of_nonneg (hPn t)]
    change periodizedBath β C.val t ≤ B
    rw [←periodizedBath_centered β C.val t]
    change periodizedBath β C.val (centeredPhysicalLag β t)≤1+(∫ x,C.val x)/(β/2)
    linarith
  let K : ColdIterBath := ⟨fun x => min 1 (P x),measurable_const.min hP,fun x => by
    have hnon : 0≤min 1 (P x) := le_min zero_le_one (hPn x)
    rw [abs_of_nonneg hnon]
    exact min_le_left _ _⟩
  have hKn (x : ℝ) : 0≤K.val x := le_min zero_le_one (hPn x)
  have hKsup (t : ℝ) : (physicalCircleUpdate prior hΓ hβ K).val t≤K.val t := by
    change (physicalCircleUpdate prior hΓ hβ K).val t≤min 1 (P t)
    apply le_min (abs_le.mp ((physicalCircleUpdate prior hΓ hβ K).property.2 t)).2
    let u := centeredPhysicalLag β t
    have hu := centeredPhysicalLag_mem hβ t
    have hz : (0:ℝ)∈Icc (-(β/2)) (β/2) := ⟨by linarith,by linarith⟩
    have hComp := physicalLoopWindow_pair_mono_bounded μ prior hΓ hβ hz hu
      K.property.1 hP zero_le_one hB K.property.2 hPb hKn (fun x => min_le_right _ _)
    exact hComp.trans ((cover u hu).trans_eq (periodizedBath_centered β C.val t))
  intro t
  have heq : physicalCircleDepthSup prior hΓ β t=(physicalCircleLeast prior hΓ hβ).val t := by
    simp only [physicalCircleDepthSup,physicalCircleIterAt,dif_pos hβ,physicalCircleLeast,depthSupBath]
  rw [heq]
  exact (physicalCircleLeast_le_super prior hΓ hβ hKn hKsup t).trans (min_le_right _ _)

end SKCold
end
#print axioms SKCold.physicalLoopWindow_pair_mono_bounded
#print axioms SKCold.physicalCircleDepthSup_upper_from_uncut
