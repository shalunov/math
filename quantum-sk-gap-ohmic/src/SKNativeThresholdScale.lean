module
public import SKNativeThresholdScaledWindow

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped ENNReal Classical
namespace SKCold

/-- Only the containing-window comparison for one fixed physical prior.
This is an explicitly typed optional import boundary; it is the
finite alias-mesh crop order, not any rate or whole-line continuity. -/
def ContainingWindowSizeMono (μ : Measure PathP) [IsProbabilityMeasure μ] : Prop :=
  ∀ {T U s t : ℝ}, T≤U → s∈Icc (-T) T → t∈Icc (-T) T →
    ∀ {K : ColdIterBath}, (∀ t,0≤K.val t) →
    freeResponse μ T K.val (fun y=>signP y s*signP y t)≤
      freeResponse μ U K.val (fun y=>signP y s*signP y t)

/-- Literal source cofinal dilation, both directions. The faster
telegraph is represented at the slower rate by changing both clock
variables. The physical action factor is exactly a⁻². -/
theorem physicalFreeLineUpdate_dilate_eq
    {μ₁ μ₂ : Measure PathP} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {r a : ℝ} (prior₁ : RateP r μ₁) (prior₂ : RateP (a*r) μ₂)
    (hr : 0<r) (ha : 1≤a) (hSize : ContainingWindowSizeMono μ₁) {K : ColdIterBath} (hn : ∀ t,0≤K.val t) (t : ℝ) :
    let b := a⁻¹*a⁻¹
    let hb : b∈Icc (0:ℝ) 1 := ⟨by dsimp [b]; positivity,
      mul_le_one₀ (inv_le_one_of_one_le₀ ha) (inv_nonneg.mpr (zero_le_one.trans ha))
        (inv_le_one_of_one_le₀ ha)⟩
    (physicalFreeLineUpdate μ₂ (coldDilate a K)).val t=
      (physicalFreeLineUpdate μ₁ (colderScale b hb K)).val (a*t) := by
  intro b hb
  let L := colderScale b hb K
  have hL (t : ℝ) : 0≤L.val t := mul_nonneg hb.1 (hn t)
  change (⨆ T : ℕ,containedFreeWindowResponse μ₂ (coldDilate a K) T t)=
    (⨆ T : ℕ,containedFreeWindowResponse μ₁ L T (a*t))
  have ha0 := zero_lt_one.trans_le ha
  have hb₁ : BddAbove (range fun d : ℕ => containedFreeWindowResponse μ₁ L d (a*t)) := by
    refine ⟨1,?_⟩
    rintro x ⟨d,rfl⟩
    exact (abs_le.mp (containedFreeWindowResponse_abs L d (a*t))).2
  have hb₂ : BddAbove (range fun d : ℕ => containedFreeWindowResponse μ₂ (coldDilate a K) d t) := by
    refine ⟨1,?_⟩
    rintro x ⟨d,rfl⟩
    exact (abs_le.mp (containedFreeWindowResponse_abs (coldDilate a K) d t)).2
  have hWin (T : ℕ) (hT : |t|<(T:ℝ)) :
      freeResponse μ₂ T (coldDilate a K).val (fun y=>signP y 0*signP y t)=
        freeResponse μ₁ (a*T) L.val (fun y=>signP y 0*signP y (a*t)) := by
    have hh := rateFamily_freeWindow_dilate_eq prior₁ prior₂ hr ha
      (u:=0) (v:=t) (T:=(T:ℝ))
      ⟨neg_nonpos.mpr (Nat.cast_nonneg T),Nat.cast_nonneg T⟩
      ⟨(abs_lt.mp hT).1.le,(abs_lt.mp hT).2.le⟩ hn
    simpa only [mul_zero,L,b] using hh
  apply le_antisymm <;> apply ciSup_le
  · intro T
    by_cases hT : |t|<(T:ℝ)
    · obtain ⟨U,hU⟩ := exists_nat_gt (a*(T:ℝ))
      have hCut : |a*t|<(U:ℝ) := by
        rw [abs_mul,abs_of_pos ha0]
        exact (mul_lt_mul_of_pos_left hT ha0).trans hU
      refine le_trans ?_ (le_ciSup hb₁ U)
      rw [containedFreeWindowResponse,if_pos hT,containedFreeWindowResponse,if_pos hCut,hWin T hT]
      have hTc : |a*t|≤a*(T:ℝ) := by rw [abs_mul,abs_of_pos ha0]; exact mul_le_mul_of_nonneg_left hT.le ha0.le
      have hT0 := mul_nonneg ha0.le (Nat.cast_nonneg T)
      exact hSize hU.le ⟨neg_nonpos.mpr hT0,hT0⟩
        (abs_le.mp hTc) hL
    · rw [containedFreeWindowResponse,if_neg hT]
      exact (abs_le.mp ((physicalFreeLineUpdate μ₁ L).property.2 (a*t))).1
  · intro U
    by_cases hU : |a*t|<(U:ℝ)
    · obtain ⟨T,hT⟩ := exists_nat_gt ((U:ℝ)/a)
      have hUT : (U:ℝ)<a*(T:ℝ) := by
        exact (by simpa only [mul_comm] using (div_lt_iff₀ ha0).mp hT)
      have hT' : |t|<(T:ℝ) := by
        rw [abs_mul,abs_of_pos ha0] at hU
        exact lt_of_mul_lt_mul_left (hU.trans hUT) ha0.le
      refine le_trans ?_ (le_ciSup hb₂ T)
      rw [containedFreeWindowResponse,if_pos hU,containedFreeWindowResponse,if_pos hT',hWin T hT']
      exact hSize hUT.le
        ⟨neg_nonpos.mpr (Nat.cast_nonneg U),Nat.cast_nonneg U⟩ (abs_le.mp hU.le) hL
    · rw [containedFreeWindowResponse,if_neg hU]
      exact (abs_le.mp ((physicalFreeLineUpdate μ₂ (coldDilate a K)).property.2 t)).1

theorem physicalFreeLineUpdate_dilate_le
    {μ₁ μ₂ : Measure PathP} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {r a : ℝ} (prior₁ : RateP r μ₁) (prior₂ : RateP (a*r) μ₂)
    (hr : 0<r) (ha : 1≤a) (hSize : ContainingWindowSizeMono μ₁) {K : ColdIterBath} (hn : ∀ t,0≤K.val t) (t : ℝ) :
    (physicalFreeLineUpdate μ₂ (coldDilate a K)).val t≤
      (physicalFreeLineUpdate μ₁ K).val (a*t) := by
  rw [physicalFreeLineUpdate_dilate_eq prior₁ prior₂ hr ha hSize hn]
  apply physicalFreeLineUpdate_mono prior₁ hr
  · intro t
    exact mul_nonneg (by positivity) (hn t)
  · intro t
    apply mul_le_of_le_one_left (hn t)
    exact mul_le_one₀ (inv_le_one_of_one_le₀ ha) (inv_nonneg.mpr (zero_le_one.trans ha))
      (inv_le_one_of_one_le₀ ha)

end SKCold
end
#print axioms SKCold.physicalFreeLineUpdate_dilate_eq
#print axioms SKCold.physicalFreeLineUpdate_dilate_le
