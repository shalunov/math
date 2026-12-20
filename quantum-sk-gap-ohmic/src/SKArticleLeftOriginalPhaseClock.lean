module

public import SKArticleLeftRightPinClosure
public import SKR102OriginalGenericPeriodicOutput

@[expose] public section


noncomputable section
open MeasureTheory Marked Set SKCold.Winding
open scoped ENNReal intervalIntegral

namespace SKCold.ArticleLeft

/-- Exact Article left-phase clock match without an external measure
or endpoint assumption. Both finite-normalization and the original
bounded continuous even periodic bath are unchanged. -/
theorem original_left_marked_rateP_clock_closed
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ β : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β) (K : ColdIterBath)
    (hC : Continuous K.val) (hPer : Function.Periodic K.val β)
    (he : Function.Even K.val) {J : SK.Kern}
    (hMark : ∀ᵐ z ∂SK.clock2,J z=SK.r102CircleDyad β K.val z) :
    ∀ t∈centeredPeriod β, (physicalCircleUpdate prior hΓ hβ K).val t =
      SK.r102RingCov Γ β (SK.r102OrdinaryMark β J) (0,sourceClockPin β t) :=
  original_left_ordinary_mark_zero_clock_match_from_interior prior hΓ hβ K J
    (fun ha hb k hδ =>
      SK.original_generic_periodic_bath_marked_pair_to_RateP prior hΓ hβ K hC hPer he (Filter.Eventually.mono hMark (fun _ e=>e.symm))
        ha hb k hδ)

/-- Genuine left-phase fold and raw comparison once the actual sampled
terminal law and same-array cap premises are attached. The match between
the Marked and RateP models is no longer an assumption of this receiver. -/
theorem closed_original_left_witnesses_of_same_phase_contact
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ β : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β)
    {H : ℝ→ℝ} (hC : ContinuousOn H (Icc 0 β))
    {law : ProbabilityMeasure ℝ} (hH : SK.FoldedLaw β H (law : Measure ℝ))
    {q s : ℝ} (hq : 0≤q) (hqs : q≤s) (hR : SK.HankelPositive β (fun t=>H t-s))
    (K : ColdIterBath) (hKn : ∀ t,0≤K.val t) (hKcontinuous : Continuous K.val)
    (hKperiodic : Function.Periodic K.val β) (hKeven : Function.Even K.val)
    (hCap : (∫ t in 0..β,K.val t)≤1)
    {J : SK.Kern} (hMark : ∀ᵐ z ∂SK.clock2,J z=SK.r102CircleDyad β K.val z)
    (η : Measure ℝ) [IsProbabilityMeasure η]
    (hSameLag : ∀ t∈centeredPeriod β, K.val t+q=H (β*sourceClockPin β t))
    (hContact : ∀ t∈centeredPeriod β,
      H (β*sourceClockPin β t)=∫ h,
        SK.r102ArticleRawRing Γ β h (SK.r102OrdinaryMark β J) (0,sourceClockPin β t) ∂η) :
    ∃ r : Residual μ prior hΓ hβ, r.top=q ∧ r.bath=K ∧
      Nonempty (FoldedSplit r.top law) :=
  residual_witnesses_of_same_phase_contact prior hΓ hβ hC hH hq hqs hR K hKn hKperiodic hCap
    hMark η hSameLag hContact
    (original_left_marked_rateP_clock_closed prior hΓ hβ K hKcontinuous hKperiodic hKeven hMark)

end SKCold.ArticleLeft

#print axioms SKCold.ArticleLeft.original_left_marked_rateP_clock_closed
#print axioms SKCold.ArticleLeft.closed_original_left_witnesses_of_same_phase_contact
