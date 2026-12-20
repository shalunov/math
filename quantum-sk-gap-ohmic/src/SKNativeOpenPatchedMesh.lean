module
public import SKNativeOpenTimeShift

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Finset Passive Transfer Marked SKCold.Current
open scoped ENNReal Classical BigOperators
namespace SKCold

def measuredRetardedMatrix (τ : Measure ℝ) {V : Type}
    (tag : ℝ→V) (K : ℝ→ℝ) (i j : V) : ℝ :=
  (∫ q,sampleRetardedTerm tag K i j q ∂(τ.prod τ))/2

private theorem measuredRetardedTerm_int {τ : Measure ℝ} [IsFiniteMeasure τ]
    {V : Type} [MeasurableSpace V] [MeasurableSingletonClass V]
    {tag : ℝ→V} (ht : Measurable tag) (K : ColdIterBath) (i j : V) :
    Integrable (sampleRetardedTerm tag K.val i j) (τ.prod τ) := by
  have hm : MeasurableSet (sampleRetardedLabel tag i j) :=
    (ht (measurableSet_singleton i)).prod (ht (measurableSet_singleton j))
  refine (integrable_const (1:ℝ)).mono'
    ((K.property.1.comp (measurable_fst.sub measurable_snd)).indicator hm).aestronglyMeasurable ?_
  refine Eventually.of_forall fun q=>?_
  rw [Real.norm_eq_abs]
  by_cases h : q∈sampleRetardedLabel tag i j
  · rw [sampleRetardedTerm,indicator_of_mem h]
    exact K.property.2 _
  · rw [sampleRetardedTerm,indicator_of_notMem h,abs_zero]
    exact zero_le_one

private theorem measuredRetardedTerm_nonneg {V : Type} {tag : ℝ→V} {K : ColdIterBath}
    (hn : ∀ u,0≤K.val u) (i j : V) (q : ℝ×ℝ) : 0≤sampleRetardedTerm tag K.val i j q := by
  by_cases h : q∈sampleRetardedLabel tag i j
  · rw [sampleRetardedTerm,indicator_of_mem h]
    exact hn _
  · rw [sampleRetardedTerm,indicator_of_notMem h]

theorem measuredRetardedMatrix_nonneg {τ : Measure ℝ} {V : Type} {tag : ℝ→V}
    {K : ColdIterBath} (hn : ∀ u,0≤K.val u) (i j : V) :
    0≤measuredRetardedMatrix τ tag K.val i j :=
  div_nonneg (integral_nonneg (measuredRetardedTerm_nonneg hn i j)) (by norm_num)

theorem measuredRetardedMatrix_mono_time {τ τ' : Measure ℝ} [IsFiniteMeasure τ'] (hτ : τ≤τ')
    {V : Type} [MeasurableSpace V] [MeasurableSingletonClass V]
    {tag : ℝ→V} (ht : Measurable tag) {K : ColdIterBath} (hn : ∀ u,0≤K.val u) (i j : V) :
    measuredRetardedMatrix τ tag K.val i j≤measuredRetardedMatrix τ' tag K.val i j := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact integral_mono_measure (Measure.prod_mono hτ hτ)
    (Eventually.of_forall fun q=>measuredRetardedTerm_nonneg hn i j q)
    (measuredRetardedTerm_int ht K i j)

theorem measuredSampleAction_eq_array {τ : Measure ℝ} [IsFiniteMeasure τ]
    {V : Type} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {tag : ℝ→V} (ht : Measurable tag) (K : ColdIterBath) (σ : V→ℝ) (y : PathP) :
    measuredSampleAction τ K.val (fun _ t=>σ (tag t)) y =
      ∑ i : V,∑ j : V,measuredRetardedMatrix τ tag K.val i j*(σ i*σ j) := by
  have he (q : ℝ×ℝ) :
      σ (tag q.1)*K.val (q.1-q.2)*σ (tag q.2)=
        ∑ i : V,∑ j : V,sampleRetardedTerm tag K.val i j q*(σ i*σ j) := by
    rw [Finset.sum_eq_single (tag q.1)]
    · rw [Finset.sum_eq_single (tag q.2)]
      · have h : q∈sampleRetardedLabel tag (tag q.1) (tag q.2) := ⟨rfl,rfl⟩
        rw [sampleRetardedTerm,indicator_of_mem h]
        ring
      · intro j _ hj
        have n : q∉sampleRetardedLabel tag (tag q.1) j := fun h=>hj h.2.symm
        rw [sampleRetardedTerm,indicator_of_notMem n,zero_mul]
      · simp
    · intro i _ hi
      apply Finset.sum_eq_zero
      intro j _
      have n : q∉sampleRetardedLabel tag i j := fun h=>hi h.1.symm
      rw [sampleRetardedTerm,indicator_of_notMem n,zero_mul]
    · simp
  unfold measuredSampleAction
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _
    (fun j _=>(measuredRetardedTerm_int ht K i j).mul_const _))]
  simp_rw [integral_finsetSum _ (fun j _=>(measuredRetardedTerm_int ht K _ j).mul_const _),
    integral_mul_const,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold measuredRetardedMatrix
  ring

def measuredAliasPair (μ : Measure PathP) (β : ℝ) (τ : Measure ℝ) (K : ColdIterBath)
    (m : ℕ) (s t : ℝ) : ℝ :=
  ratioP μ (fun y=>Real.exp (measuredSampleAction τ K.val (circleAliasSignal β m) y))
    (fun y=>circleAliasSignal β m y s*circleAliasSignal β m y t)

theorem measuredAliasPair_centered (μ : Measure PathP) (β T : ℝ) (K : ColdIterBath)
    (m : ℕ) (s t : ℝ) :
    measuredAliasPair μ β (freeTime T) K m s t=aliasGibbsPair μ β T K.val m s t := rfl

/-- Native open Markov sampling with a restricted interaction patch.
The actual open backbone is held fixed while the measured retarded
array is changed; no condition is inserted at the patch endpoints. -/
theorem measuredAliasPair_normalized {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ β : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β)
    (τ : Measure ℝ) [IsFiniteMeasure τ] (K : ColdIterBath)
    (m : ℕ) (s t : ℝ) :
    measuredAliasPair μ β τ K m s t =
      spinExpect (bondAction (meshSrc m) (meshDst m)
        (openMatrixJ (meshFreeBond (rho Γ (circleCellStep β m)))
          (measuredRetardedMatrix τ (circleCellTag β m) K.val)))
        (endpointParity (circleCellTag β m s) (circleCellTag β m t)) := by
  let ts (i : Fin (m+1)) := circleCellSite β m i.castSucc
  have hr : regular (circleCellStep β m) ts := by
    intro i j
    simp only [ts,circleCellSite,Fin.val_castSucc]
    ring
  have hw (y : PathP) : measuredSampleAction τ K.val (circleAliasSignal β m) y =
      boolArrayAction (measuredRetardedMatrix τ (circleCellTag β m) K.val) (sampleP ts y) :=
    measuredSampleAction_eq_array (circleCellTag_meas β m) K
      (fun i=>signP y (ts i)) y
  unfold measuredAliasPair
  simp_rw [hw]
  exact original_open_array_samples prior hΓ (circleCellStep_pos hβ m) hr _ _ _

theorem measuredAliasPair_mono_time {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ β : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β)
    {τ τ' : Measure ℝ} [IsFiniteMeasure τ] [IsFiniteMeasure τ'] (hτ : τ≤τ')
    (K : ColdIterBath) (hn : ∀ u,0≤K.val u) (m : ℕ) (s t : ℝ) :
    measuredAliasPair μ β τ K m s t≤measuredAliasPair μ β τ' K m s t := by
  rw [measuredAliasPair_normalized prior hΓ hβ τ K m s t,
    measuredAliasPair_normalized prior hΓ hβ τ' K m s t]
  apply originalSpin_expect_boundary_delete
  · intro e
    cases e with
    | inl i =>
      have h := rho_range hΓ (circleCellStep_pos hβ m)
      exact meshFreeBond_nonneg h.1 h.2
    | inr i => exact measuredRetardedMatrix_nonneg hn i.1 i.2
  · intro e
    cases e with
    | inl i => exact le_rfl
    | inr i => exact measuredRetardedMatrix_mono_time hτ (circleCellTag_meas β m) hn i.1 i.2

end SKCold
end
#print axioms SKCold.measuredSampleAction_eq_array
#print axioms SKCold.measuredAliasPair_normalized
#print axioms SKCold.measuredAliasPair_mono_time
