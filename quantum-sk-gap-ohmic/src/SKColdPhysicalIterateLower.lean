module
public import SKColdPhysicalColdCrop

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped Classical
namespace SKCold

theorem centeredPhysicalLag_mem {β : ℝ} (hβ : 0<β) (s : ℝ) :
    centeredPhysicalLag β s∈Icc (-(β/2)) (β/2) := by
  have he : β*(s/β+1/2)=s+β/2 := by field_simp
  have h₁ := mul_le_mul_of_nonneg_left (Int.floor_le (s/β+1/2)) hβ.le
  have h₂ := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (s/β+1/2)) hβ
  rw [he] at h₁ h₂
  unfold centeredPhysicalLag
  exact ⟨by linarith,by linarith⟩

theorem physicalCircleIter_nonneg {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ β : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β) (j : ℕ) :
    ∀ t,0≤(physicalCircleIter prior hΓ hβ j).val t := by
  induction j with
  | zero => simp [physicalCircleIter,iterZeroBath]
  | succ j ih =>
    intro t
    let K := physicalCircleIter prior hΓ hβ j
    change 0≤freeResponse (physicalLoopPrior μ β) (β/2) K.val
      (fun y => signP y 0*signP y (centeredPhysicalLag β t))
    have h₀ : (0:ℝ)∈Icc (-(β/2)) (β/2) := ⟨by linarith,by linarith⟩
    exact physicalLoopWindow_pair_nonneg μ prior hΓ hβ h₀ (centeredPhysicalLag_mem hβ t)
      K.property.1 zero_le_one K.property.2 ih

theorem physicalFreeLineIter_nonneg {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (j : ℕ) :
    ∀ t,0≤(physicalFreeLineIter μ j).val t := by
  induction j with
  | zero => simp [physicalFreeLineIter,iterZeroBath]
  | succ j ih =>
    intro t
    let K := physicalFreeLineIter μ j
    change 0≤⨆ T : ℕ, containedFreeWindowResponse μ K T t
    obtain ⟨T,hT⟩ := exists_nat_gt |t|
    have ht := abs_lt.mp hT
    have h₀ : (0:ℝ)∈Icc (- (T:ℝ)) (T:ℝ) := by
      have hN : 0≤(T:ℝ) := Nat.cast_nonneg T
      exact ⟨neg_nonpos.mpr hN,hN⟩
    have h₁ : t∈Icc (- (T:ℝ)) (T:ℝ) := ⟨ht.1.le,ht.2.le⟩
    have hnon := physicalFreeWindow_pair_nonneg μ prior hΓ h₀ h₁
      K.property.1 zero_le_one K.property.2 ih
    have hb : BddAbove (range fun d : ℕ => containedFreeWindowResponse μ K d t) := by
      refine ⟨1,?_⟩
      rintro x ⟨d,rfl⟩
      exact (abs_le.mp (containedFreeWindowResponse_abs K d t)).2
    have hl : 0≤containedFreeWindowResponse μ K T t := by
      simpa only [containedFreeWindowResponse,if_pos hT] using hnon
    exact hl.trans (le_ciSup hb T)

/-- The actual finite-depth iteration has the required clip inequality
in the full continuum circle, for every real period sufficiently larger
than the retained free window. No a priori convergence assumption. -/
theorem actualColdClipCrop_of_original {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) :
    ActualColdClipCrop prior hΓ := by
  intro j T t hT
  filter_upwards [eventually_ge_atTop (2*(T:ℝ)+1)] with β hβlarge
  have hN : 0≤(T:ℝ) := Nat.cast_nonneg T
  have hβ : 0<β := by linarith
  have hWin : (T:ℝ)<β/2 := by linarith
  let L := physicalCircleIter prior hΓ hβ j
  let F := physicalFreeLineIter μ j
  let K : ℝ → ℝ := fun s => min (L.val s) (F.val s)
  have hKn (s : ℝ) : 0≤K s := le_min
    (physicalCircleIter_nonneg prior hΓ hβ j s) (physicalFreeLineIter_nonneg prior hΓ j s)
  have hKb (s : ℝ) : |K s|≤1 := by
    rw [abs_of_nonneg (hKn s)]
    exact (min_le_left _ _).trans (abs_le.mp (L.property.2 s)).2
  have h₀ : (0:ℝ)∈Icc (-(T:ℝ)) (T:ℝ) := ⟨neg_nonpos.mpr hN,hN⟩
  have h₁ : t∈Icc (-(T:ℝ)) (T:ℝ) := ⟨(abs_lt.mp hT).1.le,(abs_lt.mp hT).2.le⟩
  have hc := physicalCircle_freeWindow_crop μ prior hΓ hβ hWin h₀ h₁
      (L.property.1.min F.property.1) L.property.1 zero_le_one zero_le_one hKb L.property.2
      hKn (fun s => min_le_left _ _)
  simp only [physicalCircleIterAt,dif_pos hβ]
  change freeResponse μ T K (fun y => signP y 0*signP y t)≤
    freeResponse (physicalLoopPrior μ β) (β/2) L.val
      (fun y => signP y 0*signP y (centeredPhysicalLag β t))
  simpa only [centeredPhysicalLag_eq hβ (hT.trans hWin)] using hc

theorem original_fixed_depth_cold_lower_atTop {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ)
    (j : ℕ) (t : ℝ) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ β : ℝ in atTop, (physicalFreeLineIter μ j).val t-ε <
      (physicalCircleIterAt prior hΓ β j).val t :=
  actual_fixed_depth_cold_lower_atTop prior hΓ (actualColdClipCrop_of_original prior hΓ) j t hε

theorem original_depth_sup_cold_lower {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ)
    (t : ℝ) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ β : ℝ in atTop, physicalLineDepthSup (μ:=μ) t-ε <
      physicalCircleDepthSup prior hΓ β t :=
  actual_depth_sup_cold_lower prior hΓ (actualColdClipCrop_of_original prior hΓ) t hε

end SKCold
end
#print axioms SKCold.centeredPhysicalLag_mem
#print axioms SKCold.physicalCircleIter_nonneg
#print axioms SKCold.physicalFreeLineIter_nonneg
#print axioms SKCold.actualColdClipCrop_of_original
#print axioms SKCold.original_fixed_depth_cold_lower_atTop
#print axioms SKCold.original_depth_sup_cold_lower
