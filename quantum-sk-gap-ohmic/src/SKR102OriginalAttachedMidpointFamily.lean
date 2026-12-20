module

public import SKR102OriginalAttachedMidpointBase
public import SKR102LeftSelectedClock
public import SKNativeOriginalStrictThresholdInterval
public import SKOriginalStandaloneArticle

@[expose] public section


noncomputable section
open MeasureTheory Set Filter Topology Marked
open scoped ENNReal
namespace SK
open SKCold ScalarCascade

/-- A single genuine original unmarked same-frame witness. It is neither
an arbitrary trial optimizer nor an all-minimizers midpoint condition. -/
def OriginalR102AttachedMidpointAt (Γ β : ℝ) (hΓ : 0<Γ) (hb : 0<β) : Prop :=
  ∃ (N : ℕ→ℕ) (ρ : ProbabilityMeasure CloneRetained) (x : CloneRetained)
    (j : ℕ) (w : GridSpace β),
    physicalAt hΓ.le hb N ρ x j w ∧
    ∃ (α : Measure ↥Band), IsProbabilityMeasure α ∧ ∃ (z : ↥Band),
      AdmissibleTop hb (x.1 (j,j)) α z ∧
      continuumPrice Γ β (shiftedMark (β^2/4) 0 (x.1 (j,j))) α =
        physicalF Γ β (shiftedMark (β^2/4) 0 (x.1 (j,j))) ∧
      z.val≤profile Γ hb w (β/2)

/-- Exactly the unmarked base and left-amplitude conjuncts of the
article's same-center requirement, without the positive probe/secant. -/
abbrev ArticleRightUnmarkedLeftAt
    (μ : ℝ→Measure PathP) [∀ r,IsProbabilityMeasure (μ r)]
    (prior : RateFamily μ) (Γ : ℝ) : Prop :=
  ∀ (hΓ : 0<Γ) (β : ℝ) (_hb : 0<β), ∃ D : Kern,
    (fun y : ℝ×ℝ=>physicalCircleDepthSup (prior Γ hΓ) hΓ β |β*y.1-β*y.2|) =ᵐ[clock2] D ∧
    D∈optimizerSet β (physicalF Γ β) 0 ∧
    ringFree Γ β (ringField β 1 D)≤physicalF Γ β (ringField β 1 D) ∧
    ActualLeftFieldQuadratic Γ β D

/-- Same original optimizer and exact ordinary strict row profile from
one attached midpoint witness, including the saturated canonical field
at any fixed finite β. The normalization is the literal canonical Cβ. -/
theorem original_midpoint_yields_strict_stationary_contact
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ β : ℝ}
    (prior : RateP Γ μ) (hg : 1<Γ) (hCap : CappedPhysicalLine μ) (hb : 0<β)
    (mid : OriginalR102AttachedMidpointAt Γ β (zero_lt_one.trans hg) hb) :
    let C := physicalCircleDepthSup prior (zero_lt_one.trans hg) β
    ∃ D : Kern, (fun y : ℝ×ℝ=>C |β*y.1-β*y.2|) =ᵐ[clock2] D ∧
      OriginalR102StrictStationaryContact Γ β D := by
  obtain ⟨N,ρ,x,j,w,hAt,α,hProb,z,a,price,leMid⟩ := mid
  let _ : IsProbabilityMeasure α := hProb
  obtain ⟨_,D,hRep,_,hOpt,hTouch⟩ :=
    original_literal_base_of_one_attached_midpoint prior hg hCap hAt α z a price leMid
  let hΓ : 0<Γ := zero_lt_one.trans hg
  let C := physicalCircleDepthSup prior hΓ β
  obtain ⟨_,hPeriod,hEven,hNonneg,_⟩ := original_literal_circle_true_periodic_even prior hΓ hb
  have abs_C (s : ℝ) : C |s|=C s := by
    rcases le_or_gt 0 s with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h]
      exact hEven s
  have hC : D=ᵐ[clock2] r102CircleDyad β C := by
    filter_upwards [hRep] with v h
    change C |β*v.1-β*v.2|=D v at h
    simpa only [r102CircleDyad,mul_sub,abs_C] using h.symm
  obtain ⟨_,_,_,_,_,_,_,hCircle,_,_,_⟩ := (original_capped_canonical_cold_at prior hg hCap).canonical
  have hχ : (∫ s in (0:ℝ)..β,C s)<1 := by
    dsimp only [C]
    rw [original_canonical_circle_ordinary_mass prior hΓ hb]
    exact hCircle β hb
  exact ⟨D,hRep,⟨hOpt,hTouch,C,hPeriod,hNonneg,hC,hχ⟩⟩

/-- Local version: one base attachment and one genuine rescaled
attachment along a cofinal left family suffice. At t<1 the field and
inverse temperature are literally Γ/t and tβ. No continuity, common
selected branch, or change of the unmarked output field is inferred. -/
theorem original_local_unmarked_left_from_midpoints
    (μ : ℝ→Measure PathP) [∀ r,IsProbabilityMeasure (μ r)] (prior : RateFamily μ)
    {Γ β : ℝ} (hg : 1<Γ) (hCap : CappedPhysicalLine (μ Γ)) (hb : 0<β)
    (base : OriginalR102AttachedMidpointAt Γ β (zero_lt_one.trans hg) hb)
    (left : ∃ᶠ t in 𝓝[<] (1:ℝ), ∃ ht : 0<t, ∃ hgt : 1<Γ/t,
      CappedPhysicalLine (μ (Γ/t)) ∧
        OriginalR102AttachedMidpointAt (Γ/t) (t*β) (zero_lt_one.trans hgt) (mul_pos ht hb)) :
    let C := physicalCircleDepthSup (prior Γ (zero_lt_one.trans hg)) (zero_lt_one.trans hg) β
    ∃ D : Kern, (fun y : ℝ×ℝ=>C |β*y.1-β*y.2|) =ᵐ[clock2] D ∧
      D∈optimizerSet β (physicalF Γ β) 0 ∧
      ringFree Γ β (ringField β 1 D)≤physicalF Γ β (ringField β 1 D) ∧
      ActualLeftFieldQuadratic Γ β D := by
  let hΓ : 0<Γ := zero_lt_one.trans hg
  obtain ⟨D,hD,bc⟩ := original_midpoint_yields_strict_stationary_contact (prior Γ hΓ) hg hCap hb base
  have next : ∃ᶠ t in 𝓝[<] (1:ℝ), ∃ Y : Kern,OriginalR102LeftRescaledContact Γ β t Y := by
    apply left.mono
    intro t ht
    obtain ⟨ht,hgt,hct,mid⟩ := ht
    obtain ⟨Y,_,y⟩ := original_midpoint_yields_strict_stationary_contact
      (prior (Γ/t) (zero_lt_one.trans hgt)) hgt hct (mul_pos ht hb) mid
    obtain ⟨k,pk,nk,rep,hχ⟩ := y.strict_profile
    exact ⟨Y,r102_original_left_contact_of_rescaled_selected_clock hΓ.le hb ht
      y.optimizer y.touch pk nk rep hχ.le⟩
  obtain ⟨c,pc,nc,rep,hχ⟩ := bc.strict_profile
  exact ⟨D,hD,bc.optimizer,bc.touch,
    r102_original_actual_left_quadratic_from_selected_contacts hΓ hb
      bc.optimizer bc.touch pc nc rep hχ next⟩

/-- One midpoint witness at each fixed capped field and temperature
supplies the exact article unmarked/left same-D family. The higher
fields are used solely as Quantum's checked finite-β left-amplitude
client requires; all article output quantifiers are at the given Γ. -/
theorem original_article_unmarked_left_of_capped_midpoint_family
    (μ : ℝ→Measure PathP) [∀ r,IsProbabilityMeasure (μ r)] (prior : RateFamily μ)
    (family : ∀ Γ≥PhysicalCapThreshold μ, ∀ (hΓ : 0<Γ) (β : ℝ) (hb : 0<β),
      OriginalR102AttachedMidpointAt Γ β hΓ hb) :
    ∀ Γ≥PhysicalCapThreshold μ, ArticleRightUnmarkedLeftAt μ prior Γ := by
  obtain ⟨rates,hlo₀,hlo₁,_,_,_⟩ := original_canonical_strict_threshold_interval μ prior
  have capData (r : ℝ) (hr : PhysicalCapThreshold μ≤r) :
      1<r ∧ CappedPhysicalLine (μ r) := by
    have hc : r∈PhysicalCapRates μ := by rw [rates]; exact hr
    exact ⟨hlo₀.trans_le (hlo₁.le.trans hr),hc.2⟩
  intro Γ hRate hΓ β hb
  obtain ⟨h1,hCap⟩ := capData Γ hRate
  obtain ⟨D,rep,base⟩ := original_midpoint_yields_strict_stationary_contact
    (prior Γ hΓ) h1 hCap hb (family Γ hRate hΓ β hb)
  refine ⟨D,rep,base.optimizer,base.touch,
    r102_original_actual_left_quadratic_from_higher_field_contact hΓ hb base ?_⟩
  intro r hGr b hb'
  have hr : PhysicalCapThreshold μ≤r := hRate.trans hGr.le
  obtain ⟨h1',hCap'⟩ := capData r hr
  let hr' : 0<r := zero_lt_one.trans h1'
  obtain ⟨Y,_,hy⟩ := original_midpoint_yields_strict_stationary_contact
    (prior r hr') h1' hCap' hb' (family r hr hr' b hb')
  exact ⟨Y,hy⟩

/-- Pure type audit of the exact import frontier. The established article
right gate does contain the unmarked/left fields returned above. This
lemma drops the right secant; it does not manufacture it. -/
theorem article_right_realized_retains_unmarked_left
    (μ : ℝ→Measure PathP) [∀ r,IsProbabilityMeasure (μ r)] (prior : RateFamily μ)
    (realized : ArticleRightRealization μ prior) :
    ∀ Γ≥PhysicalCapThreshold μ, ArticleRightUnmarkedLeftAt μ prior Γ := by
  intro Γ hRate hΓ β hb
  obtain ⟨D,rep,opt,touch,left,_⟩ := (realized Γ hRate).same_center hΓ β hb
  exact ⟨D,rep,opt,touch,left⟩

end SK
#print axioms SK.original_midpoint_yields_strict_stationary_contact
#print axioms SK.original_local_unmarked_left_from_midpoints
#print axioms SK.original_article_unmarked_left_of_capped_midpoint_family
#print axioms SK.article_right_realized_retains_unmarked_left
