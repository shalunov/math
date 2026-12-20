module
public import SKNativeOpenPatchedMesh
public import SKNativeOpenOrderedWindow
public import SKNativeThresholdRate

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped ENNReal Classical
namespace SKCold

def shiftedAliasSignal (v β : ℝ) (m : ℕ) (y : PathP) (t : ℝ) : ℝ :=
  circleAliasSignal β m (translateTape v y) (t-v)

theorem shiftedAliasSignal_joint_meas (v β : ℝ) (m : ℕ) :
    Measurable (Function.uncurry (shiftedAliasSignal v β m)) :=
  (circleAlias_joint_meas β m).comp
    (((translateTape_meas v).comp measurable_fst).prodMk (measurable_snd.sub_const v))

theorem measuredAliasPair_shifted_patch {μ : Measure PathP} (v β T : ℝ) (K : ColdIterBath)
    (m : ℕ) (s t : ℝ) :
    measuredAliasPair (Measure.map (translateTape v) μ) β (patchTime (-T-v) (T-v)) K m (s-v) (t-v) =
      ratioP μ (fun y=>Real.exp (sampleCellAction T K.val (shiftedAliasSignal v β m) y))
        (fun y=>shiftedAliasSignal v β m y s*shiftedAliasSignal v β m y t) := by
  let w : PathP→ℝ := fun y=>Real.exp
    (measuredSampleAction (patchTime (-T-v) (T-v)) K.val (circleAliasSignal β m) y)
  let g : PathP→ℝ := fun y=>circleAliasSignal β m y (s-v)*circleAliasSignal β m y (t-v)
  have hw : Measurable w := Real.measurable_exp.comp
    (measuredSampleAction_meas K.property.1 (circleAlias_joint_meas β m))
  have hg (a : ℝ) : Measurable (fun y=>circleAliasSignal β m y (a-v)) :=
    (circleAlias_joint_meas β m).comp (measurable_id.prodMk measurable_const)
  have hwg : Measurable (fun y=>w y*g y) := hw.mul ((hg s).mul (hg t))
  have he (y : PathP) : w (translateTape v y)=
      Real.exp (sampleCellAction T K.val (shiftedAliasSignal v β m) y) :=
    congrArg Real.exp (measuredSampleAction_shifted_patch v T K (circleAlias_joint_meas β m) y)
  unfold measuredAliasPair ratioP
  change (∫ y,w y*g y ∂Measure.map (translateTape v) μ)/
      (∫ y,w y ∂Measure.map (translateTape v) μ)=_
  have hN : (∫ y,w y*g y ∂Measure.map (translateTape v) μ)=∫ y,w (translateTape v y)*g (translateTape v y) ∂μ :=
    integral_map (translateTape_meas v).aemeasurable hwg.aestronglyMeasurable
  rw [hN,integral_map (translateTape_meas v).aemeasurable hw.aestronglyMeasurable]
  simp only [he,g,shiftedAliasSignal]

/-- Any finite open covariance is bounded by the *same* cofinal physical
line lag at its two marks' separation. The proof uses actual translated
tapes, retained external free edges, and finite retarded-label inclusion.
It is not an assumption that a finite open box is stationary. -/
theorem physicalWindow_pair_le_line_lag {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ T s t : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (K : ColdIterBath)
    (hn : ∀ u,0≤K.val u) (hs : s∈Icc (-T) T) (ht : t∈Icc (-T) T) :
    orderedWindowPair μ T K s t≤(physicalFreeLineUpdate μ K).val (t-s) := by
  let ν := Measure.map (translateTape s) μ
  let : IsProbabilityMeasure ν := ((Measure.isProbabilityMeasure_map_iff (translateTape_meas s).aemeasurable).2 inferInstance)
  have hν : RateP Γ ν := rate_translateTape prior s
  let τ := patchTime (-T-s) (T-s)
  obtain ⟨U,hU⟩ := exists_nat_gt (T+|s|+1)
  let β := 2*((U:ℝ)+1)
  have hβ : 0<β := by dsimp [β]; positivity
  have hUβ : (U:ℝ)<β/2 := by dsimp [β]; linarith
  have hshift (x : ℝ) (hx : x∈Icc (-T) T) : |x-s|<(U:ℝ) := by
    have hx' : |x|≤T := abs_le.mpr hx
    have hh := abs_sub x s
    linarith
  have hin : Icc (-T-s) (T-s)⊆Icc (-(U:ℝ)) (U:ℝ) := by
    intro x hx
    have h : x+s∈Icc (-T) T := ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have hh := hshift (x+s) h
    rw [add_sub_cancel_right] at hh
    exact abs_le.mp hh.le
  have hτρ : τ≤freeTime (U:ℝ) := Measure.restrict_mono_set _ hin
  have hsl : s-s∈Icc (-(U:ℝ)) (U:ℝ) := abs_le.mp (hshift s hs).le
  have htl : t-s∈Icc (-(U:ℝ)) (U:ℝ) := abs_le.mp (hshift t ht).le
  have hS (m : ℕ) (y : PathP) (x : ℝ) : |shiftedAliasSignal s β m y x|≤1 := (signUnitP _ _).le
  have hTail (y : PathP) (x : ℝ) (hx : x∈Icc (-T) T) :
      ∀ᶠ m in atTop,shiftedAliasSignal s β m y x=signP y x := by
    filter_upwards [circleAlias_interior_eventually hβ hUβ (translateTape s y)
      (abs_le.mp (hshift x hx).le)] with m hm
    rw [shiftedAliasSignal,hm,translateTape_sign,sub_add_cancel]
  have hLeft := sampleCellGibbsPair_limit (μ:=μ) (fun m=>shiftedAliasSignal_joint_meas s β m)
    hS T s t hs ht hTail K.property.1 K.property.2
  have hRight := aliasGibbsPair_open_limit (μ:=ν) hβ hUβ hsl htl K.property.1 K.property.2
  have hPatch : orderedWindowPair μ T K s t≤orderedWindowPair ν (U:ℝ) K (s-s) (t-s) := by
    apply le_of_tendsto_of_tendsto' hLeft hRight
    intro m
    rw [←measuredAliasPair_shifted_patch s β T K m s t]
    exact (measuredAliasPair_mono_time hν hΓ hβ hτρ K hn m _ _).trans_eq
      (measuredAliasPair_centered ν β (U:ℝ) K m _ _)
  have hOrd : orderedWindowPair ν (U:ℝ) K (s-s) (t-s)≤
      orderedWindowPair μ (U:ℝ) K (s-s) (t-s) :=
    physicalFreeWindow_pair_antitone_rate prior hν hΓ le_rfl hsl htl hn
  have hB : BddAbove (range fun n : ℕ=>containedFreeWindowResponse μ K n (t-s)) := by
    refine ⟨1,?_⟩
    rintro x ⟨m,rfl⟩
    exact (abs_le.mp (containedFreeWindowResponse_abs K m (t-s))).2
  have hL := le_ciSup hB U
  rw [containedFreeWindowResponse,if_pos (hshift t ht)] at hL
  rw [sub_self] at hOrd hPatch
  exact (hPatch.trans hOrd).trans hL

end SKCold
end
#print axioms SKCold.measuredAliasPair_shifted_patch
#print axioms SKCold.physicalWindow_pair_le_line_lag
