module

public import SKArticleLeftOriginalPhaseClock
public import SKR102ActualMarkedScalarContact

@[expose] public section


noncomputable section
open MeasureTheory Filter Set Topology Marked SKCold.Winding SK SK.ScalarCascade
open scoped ENNReal intervalIntegral

namespace SKCold.ArticleLeft

private theorem sourceClockPin_periodic_value {β t : ℝ} (hβ : 0<β)
    {H : ℝ→ℝ} (hPer : Function.Periodic H β) :
    H (β*sourceClockPin β t)=H t := by
  by_cases h : t<0
  · rw [sourceClockPin,if_pos h,show β*(1+t/β)=t+β by field_simp; ring]
    exact hPer t
  · rw [sourceClockPin,if_neg h,mul_div_cancel₀ _ hβ.ne']

/-- Restore the full ordinary periodic identity from the exact
centered Article phase lag, without requiring an additional full-period
hypothesis and without spending the genuine midpoint inequality. -/
theorem original_periodic_residual_eq {β q : ℝ} (hβ : 0<β)
    {H K : ℝ→ℝ} (hH : Function.Periodic H β) (hK : Function.Periodic K β)
    (hSame : ∀ t∈centeredPeriod β,K t+q=H (β*sourceClockPin β t)) :
    ∀ t,K t=H t-q := by
  intro t
  let k : ℤ := ⌊t/β+1/2⌋
  let s : ℝ := t-(k:ℝ)*β
  have hL : (k:ℝ)-1/2≤t/β := by
    linarith only [show (k:ℝ)≤t/β+1/2 from Int.floor_le _]
  have hU : t/β<(k:ℝ)+1/2 := by
    linarith only [show t/β+1/2<(k:ℝ)+1 from Int.lt_floor_add_one _]
  have hs : s∈centeredPeriod β := by
    have h1 := (le_div_iff₀ hβ).mp hL
    have h2 := (div_lt_iff₀ hβ).mp hU
    change -(β/2)≤s ∧ s<β/2
    dsimp only [s]
    constructor <;> nlinarith only [h1,h2]
  have he := hSame s hs
  rw [sourceClockPin_periodic_value hβ hH] at he
  have eK : K s=K t := hK.sub_int_mul_eq k
  have eH : H s=H t := hH.sub_int_mul_eq k
  rw [eK,eH] at he
  linarith only [he]

/-- Exact Article ordinary residual mass. The original static contact
and forward stability suffice for it, irrespective of the sign of q
or the relative position of Γ and Γ*. No connected dyad identity,
raw expectation equality, midpoint, or cold phase is assumed. -/
theorem original_unmarked_phase_ordinary_residual_mass
    {Γ β : ℝ} (hΓ : 0≤Γ) (hβ : 0<β)
    {H K : ℝ→ℝ} (hH : Function.Periodic H β) (hK : Function.Periodic K β)
    {D : Kern} (hD : r102CircleDyad β H=ᵐ[clock2] D)
    {α : Measure ↥Band} [IsProbabilityMeasure α] {z : ↥Band}
    {η : ℝ→ProbabilityMeasure ℝ}
    (opt : D∈optimizerSet β (physicalF Γ β) 0)
    (top : AdmissibleTop hβ D α z)
    (fw : actualForward hΓ hβ (shiftedMark (β^2/4) 0 D) α η)
    (contact : continuumPrice Γ β (shiftedMark (β^2/4) 0 D) α=
      physicalF Γ β (shiftedMark (β^2/4) 0 D))
    (hSame : ∀ t∈centeredPeriod β,K t+z.val=H (β*sourceClockPin β t)) :
    (∫ t in 0..β,K t)∈Ioc (0:ℝ) 1 := by
  rw [funext (original_periodic_residual_eq hβ hH hK hSame)]
  exact r102_actual_marked_literal_residual_mass hΓ hβ hH hD opt top fw contact

/-- At the zero linear mark, the exact residual spin kernel is the
same original D minus q times the unit/static dyad. The source no
longer needs a separate mark-identity premise. -/
theorem original_unmarked_phase_residual_mark
    {β q : ℝ} (hβ : 0<β)
    {H K : ℝ→ℝ} (hH : Function.Periodic H β) (hK : Function.Periodic K β)
    {D : Kern} (hD : r102CircleDyad β H=ᵐ[clock2] D)
    (hSame : ∀ t∈centeredPeriod β,K t+q=H (β*sourceClockPin β t)) :
    ∀ᵐ v ∂clock2,(D-q • probeMark hβ 0 : Kern) v=r102CircleDyad β K v := by
  have e0 : (fun _:ℝ×ℝ=>(1:ℝ)) =ᵐ[clock2] (probeMark hβ 0 : Kern) := by
    filter_upwards [(osc_mem hβ 0).coeFn_toLp] with v h
    simpa only [probeMark,oscillator,abs_zero,thermal_zero] using h.symm
  have eK := original_periodic_residual_eq hβ hH hK hSame
  filter_upwards [hD,e0,Lp.coeFn_smul q (probeMark hβ 0),Lp.coeFn_sub D (q • probeMark hβ 0)]
    with v eh eone em es
  change (q • probeMark hβ 0 : Kern) v=q*probeMark hβ 0 v at em
  change (D-q • probeMark hβ 0 : Kern) v=D v-(q • probeMark hβ 0 : Kern) v at es
  change (D-q • probeMark hβ 0 : Kern) v=K (β*(v.1-v.2))
  rw [es,em,←eone,mul_one,←eh,eK]
  rfl

/-- Exact §left realized-phase packets from the actual unmarked contact.
The terminal contact is stated with the same original supplied forward
law, in the printed coordinate y/β. The residual mass and correct
ordinary mark are both derived, as is the Marked↔RateP seam. -/
theorem closed_original_left_witnesses_of_unmarked_contact
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ β : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β)
    {H : ℝ→ℝ} (hC : ContinuousOn H (Icc 0 β)) (hHper : Function.Periodic H β)
    {law : ProbabilityMeasure ℝ} (hH : FoldedLaw β H (law : Measure ℝ))
    {D : Kern} (hD : r102CircleDyad β H=ᵐ[clock2] D)
    {α : Measure ↥Band} [IsProbabilityMeasure α] {z : ↥Band}
    {η : ℝ→ProbabilityMeasure ℝ}
    (opt : D∈optimizerSet β (physicalF Γ β) 0)
    (top : AdmissibleTop hβ D α z)
    (fw : actualForward hΓ.le hβ (shiftedMark (β^2/4) 0 D) α η)
    (contact : continuumPrice Γ β (shiftedMark (β^2/4) 0 D) α=
      physicalF Γ β (shiftedMark (β^2/4) 0 D))
    {s : ℝ} (hq : 0≤z.val) (hqs : z.val≤s) (hR : HankelPositive β (fun t=>H t-s))
    (K : ColdIterBath) (hKn : ∀ t,0≤K.val t) (hKcontinuous : Continuous K.val)
    (hKperiodic : Function.Periodic K.val β) (hKeven : Function.Even K.val)
    (hSameLag : ∀ t∈centeredPeriod β,K.val t+z.val=H (β*sourceClockPin β t))
    (hTerminal : ∀ t∈centeredPeriod β,
      H (β*sourceClockPin β t)=∫ y,
        r102ArticleRawRing Γ β (y/β) (r102OrdinaryMark β (D-z.val • probeMark hβ 0))
          (0,sourceClockPin β t) ∂(η z.val).toMeasure) :
    ∃ r : Residual μ prior hΓ hβ, r.top=z.val ∧ r.bath=K ∧
      Nonempty (FoldedSplit r.top law) := by
  let f := fun y : ℝ=>y/β
  let ν := (η z.val).toMeasure
  let M := ν.map f
  have hf : Measurable f := measurable_id.div_const _
  let _ : IsProbabilityMeasure M := ((Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance)
  let J := D-z.val • probeMark hβ 0
  have hMass :=
    (original_unmarked_phase_ordinary_residual_mass hΓ.le hβ hHper hKperiodic hD
      opt top fw contact hSameLag).2
  have hMark := original_unmarked_phase_residual_mark hβ hHper hKperiodic hD hSameLag
  have hContact (t : ℝ) (ht : t∈centeredPeriod β) :
      H (β*sourceClockPin β t)=∫ h,r102ArticleRawRing Γ β h (r102OrdinaryMark β J)
        (0,sourceClockPin β t) ∂M := by
    rw [show M=ν.map f from rfl,integral_map hf.aemeasurable
      (article_left_raw_bias_integrable hΓ.le hβ (r102OrdinaryMark β J) (0,sourceClockPin β t)
        M).aestronglyMeasurable]
    exact hTerminal t ht
  exact closed_original_left_witnesses_of_same_phase_contact prior hΓ hβ hC hH hq hqs hR K hKn
    hKcontinuous hKperiodic hKeven hMass hMark M hSameLag hContact

end SKCold.ArticleLeft

#print axioms SKCold.ArticleLeft.original_periodic_residual_eq
#print axioms SKCold.ArticleLeft.original_unmarked_phase_ordinary_residual_mass
#print axioms SKCold.ArticleLeft.original_unmarked_phase_residual_mark
#print axioms SKCold.ArticleLeft.closed_original_left_witnesses_of_unmarked_contact
