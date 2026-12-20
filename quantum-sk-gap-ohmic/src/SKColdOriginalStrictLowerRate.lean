module
public import SKColdFreeWindowPositiveSlope

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Passive Transfer Marked
open scoped Classical ENNReal BigOperators
namespace SKCold

/-- A pointwise bump for the actual second original zero-started
physical Picard iterate. Outside the marked unit interval the retained
free covariance is unchanged as a lower bound. -/
theorem original_second_picard_free_bump {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : Γ∈Icc 1 2)
    (pΓ : 0<Γ := by have := hΓ.1; linarith) (t : ℝ) :
    (ordinaryFreeLine Γ pΓ).val t+
      (Icc (1:ℝ) 2).indicator (fun _=>strictLowerBump) t≤(physicalFreeLineIter μ 2).val t := by
  let K := ordinaryFreeLine Γ pΓ
  have hOne : physicalFreeLineIter μ 1=K := by
    apply Subtype.ext
    exact funext (physicalFreeLineIter_one_free prior)
  have hTwo : physicalFreeLineIter μ 2=physicalFreeLineUpdate μ K := by
    rw [show physicalFreeLineIter μ 2=physicalFreeLineUpdate μ (physicalFreeLineIter μ 1) from rfl,hOne]
  rw [hTwo]
  by_cases ht : t∈Icc (1:ℝ) 2
  · rw [Set.indicator_of_mem ht]
    have hB : BddAbove (range fun T : ℕ=>containedFreeWindowResponse μ K T t) := by
      refine ⟨1,?_⟩
      rintro _ ⟨T,rfl⟩
      exact (abs_le.mp (containedFreeWindowResponse_abs K T t)).2
    have h3r : |t|<(3:ℝ) := abs_lt.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have h3 : |t|<((3:ℕ):ℝ) := by simpa only [Nat.cast_ofNat] using h3r
    have hL : containedFreeWindowResponse μ K 3 t≤(physicalFreeLineUpdate μ K).val t :=
      le_ciSup hB 3
    rw [containedFreeWindowResponse,if_pos h3] at hL
    exact (physicalFreeWindow_strict_above_free prior hΓ ht pΓ).trans hL
  · rw [Set.indicator_of_notMem ht,add_zero]
    exact physicalFreeLineUpdate_ge_free prior pΓ (ordinaryFreeLine_nonneg pΓ) t

/-- A completely original, spectral-free strict left exclusion:
every positive rate through 1+ε is uncapped, with ε=the fixed
checked elementary covariance gain divided by two. This does not
assert the stronger printed numerical Ward lower endpoint. -/
theorem original_strict_no_cap_near_one {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hUpper : Γ≤strictLowerCanonicalRate) :
    ¬ CappedPhysicalLine μ := by
  by_cases hlow : Γ<1
  · exact physical_no_cap_below_free_rate prior hΓ hlow
  intro hC
  let K := ordinaryFreeLine Γ hΓ
  let D := (Icc (1:ℝ) 2).indicator (fun _=>strictLowerBump)
  have h₂ : Γ∈Icc (1:ℝ) 2 :=
    ⟨le_of_not_gt hlow,hUpper.trans strictLower_constants.2.2.2.2.2⟩
  have hb (t : ℝ) : K.val t+D t≤(physicalLineLeast μ).val t :=
    (original_second_picard_free_bump prior h₂ hΓ t).trans
      (le_depthSupBath (physicalFreeLineIter μ) 2 t)
  have hDI : Integrable D := by
    have hM : volume (Icc (1:ℝ) 2) ≠ ⊤ := by
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_ne_top
    have hS : IntegrableOn (fun _ : ℝ=>strictLowerBump) (Icc 1 2) volume :=
      integrableOn_const hM
    exact hS.integrable_indicator measurableSet_Icc
  have hIntD : (∫ t,D t)=strictLowerBump := by
    change (∫ t,(Icc (1:ℝ) 2).indicator (fun _=>strictLowerBump) t)=strictLowerBump
    rw [integral_indicator_const _ measurableSet_Icc,smul_eq_mul,measureReal_def,
      Real.volume_Icc,show (2:ℝ)-1=1 by norm_num,ENNReal.ofReal_one,ENNReal.toReal_one,one_mul]
  have hI := integral_mono ((ordinaryFreeLine_mass hΓ).1.add hDI) hC.1 hb
  change (∫ t,K.val t+D t)≤lineMass (physicalLineLeast μ) at hI
  rw [integral_add (ordinaryFreeLine_mass hΓ).1 hDI,hIntD,
    show (∫ t,K.val t)=1/Γ from (ordinaryFreeLine_mass hΓ).2] at hI
  have hm : 1/Γ+strictLowerBump≤1 := hI.trans hC.2
  have hRecip : 1-(Γ-1)≤1/Γ := (le_div_iff₀ hΓ).mpr (by nlinarith [sq_nonneg (Γ-1)])
  have hb₀ := strictLower_constants.2.2.1
  unfold strictLowerCanonicalRate at hUpper
  linarith

end SKCold
end
#print axioms SKCold.original_second_picard_free_bump
#print axioms SKCold.original_strict_no_cap_near_one
