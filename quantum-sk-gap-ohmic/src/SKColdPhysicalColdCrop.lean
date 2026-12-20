module
public import SKColdActualIterateAtTop
public import SKColdCircleCellSignals
public import SKColdSampleCellWeights

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked SKCold.Current
open scoped Classical
namespace SKCold

private theorem circleCellSite_regular (β : ℝ) (m : ℕ) :
    regular (circleCellStep β m) (circleCellSite β m) := by
  intro i j
  unfold circleCellSite
  ring

private theorem circleCellSite_short_regular (β : ℝ) (m : ℕ) :
    regular (circleCellStep β m) (fun i : Fin (m+1) => circleCellSite β m i.castSucc) := by
  intro i j
  simpa only [Fin.val_castSucc] using circleCellSite_regular β m i.castSucc j.castSucc

def aliasGibbsPair (μ : Measure PathP) (β T : ℝ) (K : ℝ → ℝ) (m : ℕ) (s t : ℝ) : ℝ :=
  ratioP μ (fun y => Real.exp (sampleCellAction T K (circleAliasSignal β m) y))
    (fun y => circleAliasSignal β m y s*circleAliasSignal β m y t)

private theorem alias_action_eq_array (β T : ℝ) (m : ℕ) {K : ℝ → ℝ} {B : ℝ}
    (hK : Measurable K) (hB : 0≤B) (hKb : ∀ u, |K u|≤B) (y : PathP) :
    sampleCellAction T K (circleAliasSignal β m) y =
      boolArrayAction (sampleRetardedMatrix (circleCellTag β m) T K)
        (sampleP (fun i : Fin (m+1) => circleCellSite β m i.castSucc) y) :=
  sampleCellAction_eq_matrix (circleCellTag_meas β m) T hK hB hKb
    (fun i => signP y (circleCellSite β m i.castSucc)) y

theorem aliasGibbsPair_open (μ : Measure PathP) [IsProbabilityMeasure μ]
    {Γ β : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β)
    (T : ℝ) (m : ℕ) {K : ℝ → ℝ} {B : ℝ}
    (hK : Measurable K) (hB : 0≤B) (hKb : ∀ u,|K u|≤B) (s t : ℝ) :
    aliasGibbsPair μ β T K m s t =
      spinExpect (bondAction (meshSrc m) (meshDst m)
        (openMatrixJ (meshFreeBond (rho Γ (circleCellStep β m)))
          (sampleRetardedMatrix (circleCellTag β m) T K)))
        (endpointParity (circleCellTag β m s) (circleCellTag β m t)) := by
  unfold aliasGibbsPair
  simp_rw [alias_action_eq_array β T m hK hB hKb]
  exact original_open_array_samples prior hΓ (circleCellStep_pos hβ m)
    (circleCellSite_short_regular β m) _ _ _

theorem aliasGibbsPair_closed (μ : Measure PathP) [IsProbabilityMeasure μ]
    {Γ β : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β)
    (T : ℝ) (m : ℕ) {K : ℝ → ℝ} {B : ℝ}
    (hK : Measurable K) (hB : 0≤B) (hKb : ∀ u,|K u|≤B) (s t : ℝ) :
    aliasGibbsPair (physicalLoopPrior μ β) β T K m s t =
      spinExpect (bondAction cyclicSrc (cyclicDst (by omega : 0<m+1))
        (fullRingMatrixJ (meshFreeBond (rho Γ (circleCellStep β m)))
          (sampleRetardedMatrix (circleCellTag β m) T K)))
        (endpointParity (circleCellTag β m s) (circleCellTag β m t)) := by
  unfold aliasGibbsPair
  simp_rw [alias_action_eq_array β T m hK hB hKb]
  exact original_closed_array_samples prior hΓ hβ (circleCellStep_pos hβ m)
    (circleCellSite_regular β m) (circleCellSite_endpoints β m).1
    (circleCellSite_endpoints β m).2 _ _ _

theorem aliasGibbsPair_open_limit {μ : Measure PathP} [IsProbabilityMeasure μ]
    {β T s t : ℝ} (hβ : 0<β) (hT : T<β/2)
    (hs : s∈Icc (-T) T) (ht : t∈Icc (-T) T)
    {K : ℝ → ℝ} {B : ℝ} (hK : Measurable K) (hKb : ∀ u,|K u|≤B) :
    Tendsto (fun m => aliasGibbsPair μ β T K m s t) atTop
      (𝓝 (freeResponse μ T K (fun y => signP y s*signP y t))) :=
  sampleCellGibbsPair_limit (circleAlias_joint_meas β)
    (fun _m y _u => (signUnitP y _).le) T s t hs ht
    (fun y _ hu => circleAlias_interior_eventually hβ hT y hu) hK hKb

theorem aliasGibbsPair_closed_limit (μ : Measure PathP) [IsProbabilityMeasure μ]
    {Γ β s t : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β)
    (hs : s∈Icc (-(β/2)) (β/2)) (ht : t∈Icc (-(β/2)) (β/2))
    {K : ℝ → ℝ} {B : ℝ} (hK : Measurable K) (hKb : ∀ u,|K u|≤B) :
    Tendsto (fun m => aliasGibbsPair (physicalLoopPrior μ β) β (β/2) K m s t) atTop
      (𝓝 (freeResponse (physicalLoopPrior μ β) (β/2) K (fun y => signP y s*signP y t))) := by
  let _ : IsProbabilityMeasure (physicalLoopPrior μ β) := physicalLoopPrior_probability prior hΓ hβ
  have hl := sampleCellGibbsPair_limit (μ:=physicalLoopPrior μ β) (circleFull_joint_meas β)
    (fun _m y _u => (signUnitP y _).le) (β/2) s t hs ht
    (fun y _ hu => circleCellSample_eq_eventually hβ y (by simpa only [neg_div] using hu)) hK hKb
  exact hl.congr' (Eventually.of_forall fun m => (circleAlias_ratio_eq_full μ β (β/2) s t m K).symm)

/-- Actual whole loop to true open window comparison under nonnegative
retarded coupling deletion. Uses the same finite vertex set at every mesh,
keeps all corresponding open free edges, and lowers only the cyclic wrap
edge plus the ordered retarded integrals. Both physical Gibbs limits are
proved for bounded measurable bath kernels; no artificial continuity,
stationarity, positivity of a probe, or exact grid/window alignment assumed. -/
theorem physicalCircle_freeWindow_crop (μ : Measure PathP) [IsProbabilityMeasure μ]
    {Γ β T s t : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β) (hT : T<β/2)
    (hs : s∈Icc (-T) T) (ht : t∈Icc (-T) T)
    {K L : ℝ → ℝ} {B C : ℝ}
    (hK : Measurable K) (hL : Measurable L) (hB : 0≤B) (hC : 0≤C)
    (hKb : ∀ u,|K u|≤B) (hLb : ∀ u,|L u|≤C)
    (hKn : ∀ u,0≤K u) (hKL : ∀ u,K u≤L u) :
    freeResponse μ T K (fun y => signP y s*signP y t)≤
      freeResponse (physicalLoopPrior μ β) (β/2) L (fun y => signP y s*signP y t) := by
  have hsc : s∈Icc (-(β/2)) (β/2) := ⟨by linarith [hs.1],hs.2.trans hT.le⟩
  have htc : t∈Icc (-(β/2)) (β/2) := ⟨by linarith [ht.1],ht.2.trans hT.le⟩
  apply le_of_tendsto_of_tendsto'
    (aliasGibbsPair_open_limit (μ:=μ) hβ hT hs ht hK hKb)
    (aliasGibbsPair_closed_limit μ prior hΓ hβ hsc htc hL hLb)
  intro m
  rw [aliasGibbsPair_open μ prior hΓ hβ T m hK hB hKb s t,
    aliasGibbsPair_closed μ prior hΓ hβ (β/2) m hL hC hLb s t]
  exact original_sameVertex_cycle_crop
    (meshFreeBond_nonneg (rho_range hΓ (circleCellStep_pos hβ m)).1
      (rho_range hΓ (circleCellStep_pos hβ m)).2)
    (sampleRetardedMatrix_nonneg _ _ hKn)
    (sampleRetardedMatrix_mono (circleCellTag_meas β m) hT.le hK hL hB hC hKb hLb hKn hKL)
    (by omega) _ _

theorem physicalFreeWindow_pair_nonneg (μ : Measure PathP) [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) {T s t : ℝ}
    (hs : s∈Icc (-T) T) (ht : t∈Icc (-T) T)
    {K : ℝ → ℝ} {B : ℝ} (hK : Measurable K) (hB : 0≤B) (hKb : ∀ u,|K u|≤B)
    (hKn : ∀ u,0≤K u) :
    0≤freeResponse μ T K (fun y => signP y s*signP y t) := by
  let β := 2*(T+1)
  have hT₀ : 0≤T := by linarith [hs.1,hs.2]
  have hβ : 0<β := by dsimp [β]; linarith
  have hT : T<β/2 := by dsimp [β]; linarith
  refine ge_of_tendsto (aliasGibbsPair_open_limit (μ:=μ) hβ hT hs ht hK hKb)
    (Eventually.of_forall fun m => ?_)
  rw [aliasGibbsPair_open μ prior hΓ hβ T m hK hB hKb s t,spinExpect]
  apply div_nonneg
  · refine originalSpinPartition_nonneg (meshSrc m) (meshDst m) (fun e => ?_) _
    cases e with
    | inl i => exact (meshFreeBond_nonneg (rho_range hΓ (circleCellStep_pos hβ m)).1
        (rho_range hΓ (circleCellStep_pos hβ m)).2)
    | inr i => exact sampleRetardedMatrix_nonneg _ _ hKn i.1 i.2
  · exact (spinPartition_empty_pos _).le

theorem physicalLoopWindow_pair_nonneg (μ : Measure PathP) [IsProbabilityMeasure μ]
    {Γ β s t : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β)
    (hs : s∈Icc (-(β/2)) (β/2)) (ht : t∈Icc (-(β/2)) (β/2))
    {K : ℝ → ℝ} {B : ℝ} (hK : Measurable K) (hB : 0≤B) (hKb : ∀ u,|K u|≤B)
    (hKn : ∀ u,0≤K u) :
    0≤freeResponse (physicalLoopPrior μ β) (β/2) K (fun y => signP y s*signP y t) := by
  refine ge_of_tendsto (aliasGibbsPair_closed_limit μ prior hΓ hβ hs ht hK hKb)
    (Eventually.of_forall fun m => ?_)
  rw [aliasGibbsPair_closed μ prior hΓ hβ (β/2) m hK hB hKb s t,spinExpect]
  apply div_nonneg
  · refine originalSpinPartition_nonneg cyclicSrc (cyclicDst (by omega : 0<m+1)) (fun e => ?_) _
    cases e with
    | inl i => exact (meshFreeBond_nonneg (rho_range hΓ (circleCellStep_pos hβ m)).1
        (rho_range hΓ (circleCellStep_pos hβ m)).2)
    | inr i => exact sampleRetardedMatrix_nonneg _ _ hKn i.1 i.2
  · exact (spinPartition_empty_pos _).le

end SKCold
end
#print axioms SKCold.physicalCircle_freeWindow_crop
#print axioms SKCold.physicalFreeWindow_pair_nonneg
#print axioms SKCold.physicalLoopWindow_pair_nonneg
