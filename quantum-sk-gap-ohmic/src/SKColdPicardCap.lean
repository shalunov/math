module
public import SKColdPhysicalPicardSpectrum
public import SKColdPhysicalLinePositive

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped Classical ENNReal
namespace SKCold

/-- The first actual free-line physical Picard update is the free
telegraph covariance, with no normalization inferred from a cut bath. -/
theorem physicalFreeLineIter_one_free {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (t : ℝ) :
    (physicalFreeLineIter μ 1).val t=rho Γ |t| := by
  have hp (T : ℕ) (hT : |t|<(T:ℝ)) :
      containedFreeWindowResponse μ iterZeroBath T t=rho Γ |t| := by
    rw [containedFreeWindowResponse,if_pos hT,freeWindow_zero_response prior,sub_zero]
  have hB : BddAbove (range fun d : ℕ=>containedFreeWindowResponse μ iterZeroBath d t) := by
    refine ⟨1,?_⟩
    rintro x ⟨d,rfl⟩
    exact (abs_le.mp (containedFreeWindowResponse_abs iterZeroBath d t)).2
  change (⨆ T : ℕ,containedFreeWindowResponse μ iterZeroBath T t)=rho Γ |t|
  apply le_antisymm
  · apply ciSup_le
    intro T
    by_cases hT : |t|<(T:ℝ)
    · exact (hp T hT).le
    · rw [containedFreeWindowResponse,if_neg hT]
      exact (show (-1:ℝ)≤0 by norm_num).trans (by unfold rho; positivity)
  · obtain ⟨T,hT⟩ := exists_nat_gt |t|
    exact (hp T hT).symm.le.trans (le_ciSup hB T)

/-- The exact first nonzero actual iterate has its literal Dirac line at
the physical free gap 2Γ and saturates the Ward second cap. -/
def physicalFreeLineIter_one_spectrum {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) :
    PhysicalPicardSpectrum Γ (physicalFreeLineIter μ 1).val := by
  let ν : ProbabilityMeasure ℝ := ⟨Measure.dirac (2*Γ),inferInstance⟩
  refine ⟨ν,?_,?_,?_⟩
  · change ∀ᵐ w ∂(Measure.dirac (2*Γ)),0≤w
    exact (ae_dirac_iff (a:=2*Γ) (p:=fun w : ℝ=>0≤w)
      (measurableSet_le measurable_const measurable_id)).2 (by positivity)
  · change (∫⁻ w,ENNReal.ofReal (w^2) ∂Measure.dirac (2*Γ))≤ENNReal.ofReal (4*Γ^2)
    rw [lintegral_dirac' _ (by fun_prop), show (2*Γ)^2=4*Γ^2 by ring]
  · intro t
    change (physicalFreeLineIter μ 1).val t=∫ w,Real.exp (-w*|t|) ∂Measure.dirac (2*Γ)
    rw [physicalFreeLineIter_one_free prior,integral_dirac]
    unfold rho
    congr 1
    ring

/-- Under any original physical capped supersolution, *every* actual
Picard iterate and its actual pointwise supremum are integrable and
obey the same ordinary-time mass cap. No spectral output property enters. -/
theorem physicalPicard_cap_of_original_super {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (B : ColdIterBath)
    (hBn : ∀ t,0≤B.val t) (hBI : Integrable B.val)
    (hMs : (∫ t,B.val t)≤1)
    (hSuper : ∀ t,(physicalFreeLineUpdate μ B).val t≤B.val t) :
    (∀ j, Integrable (physicalFreeLineIter μ j).val ∧ (∫ t,(physicalFreeLineIter μ j).val t)≤1) ∧
      Integrable (physicalLineLeast μ).val ∧ (∫ t,(physicalLineLeast μ).val t)≤1 := by
  have hL := physicalLineLeast_le_super prior hΓ hBn hSuper
  have hn (t : ℝ) : 0≤(physicalLineLeast μ).val t :=
    depthSupBath_nonneg (physicalFreeLineIter μ) (physicalFreeLineIter_nonneg prior hΓ) t
  have hI : Integrable (physicalLineLeast μ).val :=
    hBI.mono' (physicalLineLeast μ).property.1.aestronglyMeasurable
      (Eventually.of_forall fun t=>by rw [Real.norm_eq_abs,abs_of_nonneg (hn t)]; exact hL t)
  have hm := (integral_mono hI hBI hL).trans hMs
  refine ⟨?_,hI,hm⟩
  intro j
  have hJ : ∀ t,(physicalFreeLineIter μ j).val t≤(physicalLineLeast μ).val t :=
    le_depthSupBath (physicalFreeLineIter μ) j
  have hIJ : Integrable (physicalFreeLineIter μ j).val :=
    hI.mono' (physicalFreeLineIter μ j).property.1.aestronglyMeasurable
      (Eventually.of_forall fun t=>by
        rw [Real.norm_eq_abs,abs_of_nonneg (physicalFreeLineIter_nonneg prior hΓ j t)]
        exact hJ t)
  exact ⟨hIJ,(integral_mono hIJ hI hJ).trans hm⟩

end SKCold
end
#print axioms SKCold.physicalFreeLineIter_one_free
#print axioms SKCold.physicalFreeLineIter_one_spectrum
#print axioms SKCold.physicalPicard_cap_of_original_super
