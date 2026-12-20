module
public import SKColdPhysicalIterateLower

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked SKCold.Current
open scoped Classical
namespace SKCold

theorem physicalLoopWindow_pair_mono (μ : Measure PathP) [IsProbabilityMeasure μ]
    {Γ β s t : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β)
    (hs : s∈Icc (-(β/2)) (β/2)) (ht : t∈Icc (-(β/2)) (β/2))
    {K L : ColdIterBath} (hKn : ∀ x,0≤K.val x) (hKL : ∀ x,K.val x≤L.val x) :
    freeResponse (physicalLoopPrior μ β) (β/2) K.val (fun y => signP y s*signP y t)≤
    freeResponse (physicalLoopPrior μ β) (β/2) L.val (fun y => signP y s*signP y t) := by
  apply le_of_tendsto_of_tendsto'
    (aliasGibbsPair_closed_limit μ prior hΓ hβ hs ht K.property.1 K.property.2)
    (aliasGibbsPair_closed_limit μ prior hΓ hβ hs ht L.property.1 L.property.2)
  intro m
  rw [aliasGibbsPair_closed μ prior hΓ hβ (β/2) m K.property.1 zero_le_one K.property.2,
    aliasGibbsPair_closed μ prior hΓ hβ (β/2) m L.property.1 zero_le_one L.property.2]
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
      exact sampleRetardedMatrix_mono (circleCellTag_meas β m) le_rfl K.property.1 L.property.1
        zero_le_one zero_le_one K.property.2 L.property.2 hKn hKL i.1 i.2

theorem physicalFreeWindow_pair_mono (μ : Measure PathP) [IsProbabilityMeasure μ]
    {Γ T s t : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ)
    (hs : s∈Icc (-T) T) (ht : t∈Icc (-T) T)
    {K L : ColdIterBath} (hKn : ∀ x,0≤K.val x) (hKL : ∀ x,K.val x≤L.val x) :
    freeResponse μ T K.val (fun y => signP y s*signP y t)≤
    freeResponse μ T L.val (fun y => signP y s*signP y t) := by
  let β := 2*(T+1)
  have hT₀ : 0≤T := by linarith [hs.1,hs.2]
  have hβ : 0<β := by dsimp [β]; linarith
  have hT : T<β/2 := by dsimp [β]; linarith
  apply le_of_tendsto_of_tendsto'
    (aliasGibbsPair_open_limit (μ:=μ) hβ hT hs ht K.property.1 K.property.2)
    (aliasGibbsPair_open_limit (μ:=μ) hβ hT hs ht L.property.1 L.property.2)
  intro m
  rw [aliasGibbsPair_open μ prior hΓ hβ T m K.property.1 zero_le_one K.property.2,
    aliasGibbsPair_open μ prior hΓ hβ T m L.property.1 zero_le_one L.property.2]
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
      exact sampleRetardedMatrix_mono (circleCellTag_meas β m) le_rfl K.property.1 L.property.1
        zero_le_one zero_le_one K.property.2 L.property.2 hKn hKL i.1 i.2

theorem physicalCircleUpdate_mono {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ β : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β)
    {K L : ColdIterBath} (hK : ∀ x,0≤K.val x) (hKL : ∀ x,K.val x≤L.val x) (t : ℝ) :
    (physicalCircleUpdate prior hΓ hβ K).val t≤(physicalCircleUpdate prior hΓ hβ L).val t := by
  have h₀ : (0:ℝ)∈Icc (-(β/2)) (β/2) := ⟨by linarith,by linarith⟩
  exact physicalLoopWindow_pair_mono μ prior hΓ hβ h₀ (centeredPhysicalLag_mem hβ t) hK hKL

theorem physicalFreeLineUpdate_mono {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ)
    {K L : ColdIterBath} (hK : ∀ x,0≤K.val x) (hKL : ∀ x,K.val x≤L.val x) (t : ℝ) :
    (physicalFreeLineUpdate μ K).val t≤(physicalFreeLineUpdate μ L).val t := by
  change (⨆ T : ℕ,containedFreeWindowResponse μ K T t)≤(⨆ T : ℕ,containedFreeWindowResponse μ L T t)
  have hb : BddAbove (range fun d : ℕ => containedFreeWindowResponse μ L d t) := by
    refine ⟨1,?_⟩
    rintro x ⟨d,rfl⟩
    exact (abs_le.mp (containedFreeWindowResponse_abs L d t)).2
  apply ciSup_le
  intro T
  apply le_trans ?_ (le_ciSup hb T)
  unfold containedFreeWindowResponse
  by_cases hT : |t|<(T:ℝ)
  · rw [if_pos hT,if_pos hT]
    have hN : 0≤(T:ℝ) := Nat.cast_nonneg T
    exact physicalFreeWindow_pair_mono μ prior hΓ ⟨neg_nonpos.mpr hN,hN⟩
      ⟨(abs_lt.mp hT).1.le,(abs_lt.mp hT).2.le⟩ hK hKL
  · simp only [if_neg hT,le_refl]

theorem physicalCircleIter_mono {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ β : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β) (t : ℝ) :
    Monotone (fun j => (physicalCircleIter prior hΓ hβ j).val t) := by
  have hSucc (j : ℕ) : ∀ x,(physicalCircleIter prior hΓ hβ j).val x≤
      (physicalCircleIter prior hΓ hβ (j+1)).val x := by
    induction j with
    | zero => exact physicalCircleIter_nonneg prior hΓ hβ 1
    | succ j ih =>
      exact physicalCircleUpdate_mono prior hΓ hβ (physicalCircleIter_nonneg prior hΓ hβ j) ih
  exact monotone_nat_of_le_succ (fun j => hSucc j t)

theorem physicalFreeLineIter_mono {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (t : ℝ) :
    Monotone (fun j => (physicalFreeLineIter μ j).val t) := by
  have hSucc (j : ℕ) : ∀ x,(physicalFreeLineIter μ j).val x≤(physicalFreeLineIter μ (j+1)).val x := by
    induction j with
    | zero => exact physicalFreeLineIter_nonneg prior hΓ 1
    | succ j ih =>
      exact physicalFreeLineUpdate_mono prior hΓ (physicalFreeLineIter_nonneg prior hΓ j) ih
  exact monotone_nat_of_le_succ (fun j => hSucc j t)

end SKCold
end
#print axioms SKCold.physicalLoopWindow_pair_mono
#print axioms SKCold.physicalFreeWindow_pair_mono
#print axioms SKCold.physicalCircleUpdate_mono
#print axioms SKCold.physicalFreeLineUpdate_mono
#print axioms SKCold.physicalCircleIter_mono
#print axioms SKCold.physicalFreeLineIter_mono
