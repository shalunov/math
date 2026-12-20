module
public import SKArticleLeftFoldWitness
public import SKArticleLeftRawRing
public import SKR102OrderedLeftRecovery
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Marked Passive Transfer SKCold.Winding
open scoped ENNReal intervalIntegral
namespace SKCold.ArticleLeft

/-- A centered lag goes to the same ordinary-time point on the
article's left-to-right normalized circle, not to a newly chosen phase. -/
def sourceClockPin (β t : ℝ) : ℝ :=
  if t<0 then 1+t/β else t/β

theorem sourceClockPin_mem {β t : ℝ} (hβ : 0<β) (ht : t∈centeredPeriod β) :
    sourceClockPin β t∈Icc (0:ℝ) 1 := by
  change -(β/2)≤t ∧ t<β/2 at ht
  by_cases hn : t<0
  · rw [sourceClockPin,if_pos hn]
    have l : -(1/2:ℝ)≤t/β := (le_div_iff₀ hβ).mpr (by linarith only [ht.1])
    have u : t/β≤0 := div_nonpos_of_nonpos_of_nonneg hn.le hβ.le
    exact ⟨by linarith only [l],by linarith only [u]⟩
  · rw [sourceClockPin,if_neg hn]
    exact ⟨div_nonneg (le_of_not_gt hn) hβ.le,
      (div_le_one hβ).mpr (by linarith only [ht.2,hβ])⟩

theorem centered_ordinary_mass_eq {β : ℝ} (hβ : 0<β) {K : ℝ→ℝ}
    (hP : Function.Periodic K β) :
    (∫ t in centeredPeriod β,K t)=(∫ t in 0..β,K t) := by
  change (∫ t in Ico (-(β/2)) (β/2),K t)=(∫ t in 0..β,K t)
  rw [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith only [hβ])]
  have h := hP.intervalIntegral_add_eq (-(β/2)) 0
  simpa only [zero_add,show -(β/2)+β=β/2 by ring] using h

/-- Remaining sampled-phase data are deliberately separate: the
actual H−s Hankel witness and q≤s; the scalar terminal law at this
precise H, along with matching centered ordinary action and two
pin tests. Raw loop comparison, the folded atom inequality, and
the centered mass conversion are conclusions, not inputs. -/
theorem residual_witnesses_of_same_phase_contact
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ β : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β)
    {H : ℝ→ℝ} (hC : ContinuousOn H (Icc 0 β))
    {law : ProbabilityMeasure ℝ} (hH : SK.FoldedLaw β H (law : Measure ℝ))
    {q s : ℝ} (hq : 0≤q) (hqs : q≤s) (hR : SK.HankelPositive β (fun t=>H t-s))
    (K : ColdIterBath) (hKn : ∀ t,0≤K.val t) (hKperiodic : Function.Periodic K.val β)
    (hCap : (∫ t in 0..β,K.val t)≤1)
    {J : SK.Kern} (hMark : ∀ᵐ z ∂SK.clock2,J z=SK.r102CircleDyad β K.val z)
    (η : Measure ℝ) [IsProbabilityMeasure η]
    (hSameLag : ∀ t∈centeredPeriod β, K.val t+q=H (β*sourceClockPin β t))
    (hContact : ∀ t∈centeredPeriod β,
      H (β*sourceClockPin β t)=∫ h,
        SK.r102ArticleRawRing Γ β h (SK.r102OrdinaryMark β J) (0,sourceClockPin β t) ∂η)
    (hZeroMatch : ∀ t∈centeredPeriod β, (physicalCircleUpdate prior hΓ hβ K).val t =
      SK.r102RingCov Γ β (SK.r102OrdinaryMark β J) (0,sourceClockPin β t)) :
    ∃ r : Residual μ prior hΓ hβ, r.top=q ∧ r.bath=K ∧
      Nonempty (FoldedSplit r.top law) := by
  obtain ⟨f,_⟩ := original_same_phase_folded_split_of_radius hβ hC hH hq hqs hR
  have hMass : (∫ t in centeredPeriod β,K.val t)≤1 :=
    (centered_ordinary_mass_eq hβ hKperiodic).le.trans hCap
  have hJ : ∀ᵐ z ∂SK.clock2,0≤SK.r102OrdinaryMark β J z := by
    filter_upwards [hMark,MeasureTheory.Lp.coeFn_smul (β^2/2) J] with z hz hs
    change SK.r102OrdinaryMark β J z=(β^2/2)*J z at hs
    rw [hs,hz]
    exact mul_nonneg (by positivity) (hKn _)
  have hRaw (t : ℝ) (ht : t∈centeredPeriod β) :
      (physicalCircleUpdate prior hΓ hβ K).val t≤K.val t+q := by
    rw [hZeroMatch t ht,hSameLag t ht,hContact t ht]
    exact SK.article_left_actual_raw_mixture_lower hΓ hβ hJ (show (0:ℝ)∈Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
      (sourceClockPin_mem hβ ht) η
  exact ⟨⟨q,K,hq,hKn,hMass,hRaw⟩,rfl,rfl,⟨f⟩⟩

end SKCold.ArticleLeft
end

#print axioms SKCold.ArticleLeft.sourceClockPin_mem
#print axioms SKCold.ArticleLeft.centered_ordinary_mass_eq
#print axioms SKCold.ArticleLeft.residual_witnesses_of_same_phase_contact
