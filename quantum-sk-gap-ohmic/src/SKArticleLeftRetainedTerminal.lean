module

public import SKArticleLeftOriginalCap
public import SKRSpinLaw
public import SKR102OriginalResidualFields

@[expose] public section


noncomputable section
open MeasureTheory Filter Set Topology ProbabilityTheory Marked Micro SKCold.Winding
open scoped ENNReal intervalIntegral
namespace SK
open ScalarCascade

/-- Add the true same-conditional terminal one-point product back to
the exact attached connected pair. This uses checked original Pass13
conditional stationarity and the exact exponent, not a pointwise
version of an a.e. law and not a new conditional-law hypothesis. -/
theorem article_left_actual_retained_raw_at_closed_pin
    {Γ β : ℝ} (hΓ : 0≤Γ) (hβ : 0<β) {D : Kern} {w : GridSpace β}
    (ret : retainedMark Γ hβ D w)
    {α : Measure ↥Band} [IsProbabilityMeasure α] {z : ↥Band}
    (top : AdmissibleTop hβ D α z)
    (contact : continuumPrice Γ β (shiftedMark (β^2/4) 0 D) α=
      physicalF Γ β (shiftedMark (β^2/4) 0 D))
    {η : ℝ→ProbabilityMeasure ℝ}
    (fw : actualForward hΓ hβ (shiftedMark (β^2/4) 0 D) α η)
    {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    profile Γ hβ w (β*u)=∫ y,
      r102ArticleRawRing Γ β (y/β) (r102OrdinaryMark β (D-z.val • probeMark hβ 0))
        (0,u) ∂(η z.val).toMeasure := by
  have := free_prob hΓ hβ 1
  let q := z.val
  let X := shiftedMark (β^2/4) 0 D
  let ν := (η q).toMeasure
  let B := r102OrdinaryMark β (D-q • probeMark hβ 0)
  let m := printedTerminalMean Γ β X q
  let A := fun y=>r102ArticleRawRing Γ β (y/β) B (0,u)
  let C := fun y=>spinConnected (thermalTilt Γ hβ D q y) 0 (β*u)
  have hz : (0:ℝ)∈Icc 0 β := ⟨le_rfl,hβ.le⟩
  have hs := clock_duration hβ hu
  have hC := thermal_connected hΓ ret top contact fw hz hs
  rw [zero_sub,abs_neg,abs_of_nonneg hs.1] at hC
  have hq : q=∫ y,(m y)^2 ∂ν := minimizing_top hΓ hβ contact top fw
  have hAdd (y : ℝ) : C y+(m y)^2=A y := by
    have hSt := (thermal_stationary hΓ ret.1 ret.2.2.2.1 q y).2
    have hM0 : (∫ p,spin p 0 0 ∂thermalTilt Γ hβ D q y)=m y := (hSt 0 hz).1
    have hMu : (∫ p,spin p 0 (β*u) ∂thermalTilt Γ hβ D q y)=m y := (hSt (β*u) hs).1
    dsimp only [C]
    rw [spinConnected,hM0,hMu,←pow_two,sub_add_cancel,thermal_identification hΓ hβ D q y]
    have ee : (fun p : History 1=>spinExp β X q y p)=r102RingTilt β (y/β) B := by
      funext p
      simpa only [X,B,r102PhysicalMarkedResidualField,smul_zero,add_zero] using
        r102_actual_marked_terminal_exponent_match hβ 0 D q y p
    have hm : Tame (spinExp β X q y) := spin_bounded ..
    unfold conditionalSite
    rw [reweight_int hm]
    change expoE (freeLoops 1 Γ β) (fun p=>spinExp β X q y p) _=A y
    rw [ee]
    unfold A r102ArticleRawRing
    congr 1
    funext p
    simp [crossQ,overlap,spin]
  have iA : Integrable A ν := by
    let f := fun y : ℝ=>y/β
    have hf : Measurable f := measurable_id.div_const _
    let _ : IsProbabilityMeasure (ν.map f) := ((Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance)
    exact (article_left_raw_bias_integrable hΓ hβ B (0,u) (ν.map f)).comp_aemeasurable hf.aemeasurable
  have iM : Integrable (fun y=>(m y)^2) ν := tame_int (mean_square_tame hΓ hβ X q)
  have iC : Integrable C ν := (iA.sub iM).congr (.of_forall fun y=>by
    change A y-(m y)^2=C y
    linarith only [hAdd y])
  change profile Γ hβ w (β*u)-q=∫ y,C y ∂ν at hC
  change profile Γ hβ w (β*u)=∫ y,A y ∂ν
  calc
    _ = (∫ y,C y ∂ν)+∫ y,(m y)^2 ∂ν := by linarith only [hC,hq]
    _ = ∫ y,C y+(m y)^2 ∂ν := (integral_add iC iM).symm
    _ = _ := integral_congr_ae (.of_forall hAdd)

end SK

namespace SKCold.ArticleLeft
open SK SK.ScalarCascade

/-- Realized below-phase packet at one fixed β. The raw terminal
identity is now a consequence of the attached minimizing scalar law
and true original retained Gibbs phase, not an input. The role of H
is explicitly the ordinary periodic extension of that same profile. -/
theorem closed_original_left_witnesses_of_retained_contact
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ β : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β)
    {H : ℝ→ℝ} (hC : ContinuousOn H (Icc 0 β)) (hHper : Function.Periodic H β)
    {law : ProbabilityMeasure ℝ} (hH : FoldedLaw β H (law : Measure ℝ))
    {D : Kern} {w : GridSpace β} (ret : retainedMark Γ hβ D w)
    (hProfile : ∀ t∈Icc 0 β,H t=profile Γ hβ w t)
    (hD : r102CircleDyad β H=ᵐ[clock2] D)
    {α : Measure ↥Band} [IsProbabilityMeasure α] {z : ↥Band}
    (top : AdmissibleTop hβ D α z)
    (contact : continuumPrice Γ β (shiftedMark (β^2/4) 0 D) α=
      physicalF Γ β (shiftedMark (β^2/4) 0 D))
    {s : ℝ} (hqs : z.val≤s) (hR : HankelPositive β (fun t=>H t-s))
    (K : ColdIterBath) (hKn : ∀ t,0≤K.val t) (hKcontinuous : Continuous K.val)
    (hKperiodic : Function.Periodic K.val β) (hKeven : Function.Even K.val)
    (hSameLag : ∀ t∈centeredPeriod β,K.val t+z.val=H (β*sourceClockPin β t)) :
    ∃ r : Residual μ prior hΓ hβ, r.top=z.val ∧ r.bath=K ∧
      Nonempty (FoldedSplit r.top law) := by
  obtain ⟨η,fw⟩ := construct_forward hΓ.le hβ (shiftedMark (β^2/4) 0 D) α
  have hq : 0≤z.val := by
    rw [minimizing_top hΓ.le hβ contact top fw]
    exact integral_nonneg (fun _=>sq_nonneg _)
  refine closed_original_left_witnesses_of_unmarked_contact prior hΓ hβ hC hHper hH hD
    ret.2.2.1 top fw contact hq hqs hR K hKn hKcontinuous hKperiodic hKeven hSameLag ?_
  intro t ht
  have hu := sourceClockPin_mem hβ ht
  rw [hProfile _ (clock_duration hβ hu)]
  exact article_left_actual_retained_raw_at_closed_pin hΓ.le hβ ret top contact fw hu

end SKCold.ArticleLeft

#print axioms SK.article_left_actual_retained_raw_at_closed_pin
#print axioms SKCold.ArticleLeft.closed_original_left_witnesses_of_retained_contact
