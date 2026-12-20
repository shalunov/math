module

public import SKR102OriginalPhysicalResponseTop
public import SKArticleLeftElastic

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Set Marked
open scoped Classical ENNReal Topology

namespace SK
open SKCold

/-- Standalone article line 73, retaining the argument z, not sqrt z. -/
def articleS (ρ : Measure ℝ) (z : ℝ) : ℝ :=
  ∫ w, 2*w/(w^2+z) ∂ρ

def articlePi (ρ : Measure ℝ) (z : ℝ) : ℝ :=
  articleS ρ z / (1+(articleS ρ z)^2)

private theorem article_reciprocal_coefficient {ρ : Measure ℝ} {v : ℝ}
    (h : Tendsto (fun x=>(1-Passive.axis ρ x)/x) (𝓝[>] 0) (𝓝 v)) :
    Tendsto (fun x=>((articlePi ρ (x^2))⁻¹-2)/x^2) (𝓝[>] 0) (𝓝 (v^2)) := by
  let S := Passive.axis ρ
  let F := 𝓝[>] (0:ℝ)
  have hX : Tendsto (fun x : ℝ=>x) F (𝓝 0) := nhdsWithin_le_nhds
  have hd : Tendsto (fun x=>1-S x) F (𝓝 0) := by
    have hm := h.mul hX
    rw [mul_zero] at hm
    refine hm.congr' ?_
    filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with x hx
    exact div_mul_cancel₀ _ (ne_of_gt hx)
  have hS : Tendsto S F (𝓝 1) := by
    have hh := tendsto_const_nhds (x:=(1:ℝ)) |>.sub hd
    rw [sub_zero] at hh
    exact hh.congr (fun _=>by ring)
  have hR := (h.pow 2).div hS one_ne_zero
  rw [div_one] at hR
  refine hR.congr' ?_
  filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0),
    hS (eventually_gt_nhds (show (0:ℝ)<1 by norm_num))] with x hx hs
  change ((1-S x)/x)^2/(S x)=((S x/(1+(S x)^2))⁻¹-2)/x^2
  have hx' : 0<x := hx
  have hs' : 0<S x := hs
  rw [inv_div]
  field_simp [hx'.ne',hs'.ne']
  ring

/-- Article (75)–(87) on one literal cold law. C is its physical
imaginary-time autocorrelation; no pointwise density claim is made. -/
structure ArticleCriticalAt (ν : SpectrumP) (C : ℝ→ℝ) (P : Measure ℝ) (v : ℝ) : Prop where
  static_eq_one : articleS (ν : Measure ℝ) 0 = 1
  proper_finite : IsFiniteMeasure P
  proper_fourier : ∀ s : ℝ, charFun P s = (articlePi (ν : Measure ℝ) (s^2) : ℂ)
  coefficient_pos : 0<v
  coefficient_moment : v^2 = 2*(∫ t,t^2 ∂P)
  reciprocal_limit : Tendsto (fun x=>((articlePi (ν : Measure ℝ) (x^2))⁻¹-2)/x^2)
    (𝓝[>] 0) (𝓝 (v^2))
  susceptibility_limit : Tendsto (fun x=>(1-articleS (ν : Measure ℝ) (x^2))/x)
    (𝓝[>] 0) (𝓝 v)
  cumulative_limit : Tendsto (fun x=>(ν : Measure ℝ).real (Ioc 0 x)/x^2)
    (𝓝[>] 0) (𝓝 (v/(2*Real.pi)))
  autocorrelation_limit : Tendsto (fun t=>t^2*C t) atTop (𝓝 (v/Real.pi))
  resolved_density_local_L1 : OhmicDensityLocalL1 (ν : Measure ℝ) v

private theorem article_critical_of_matched_proper {Γ : ℝ} {C : ColdIterBath}
    (s : PhysicalPicardSpectrum Γ C.val) (σ : Measure ℝ) [IsFiniteMeasure σ]
    (hσ : ∀ᵐ w ∂σ,0<w) (hI : Integrable C.val) (hMass : lineMass C=1)
    (removal : Transfer.Removal (fun _ : Unit=>C.val) C.val (fun _=>σ))
    (data : CanonicalGapIntegratedAt s σ) :
    ArticleCriticalAt s.law C.val (Transfer.proper σ) (Real.sqrt (Transfer.slope (Transfer.proper σ))) := by
  let ρ : Measure ℝ := s.law
  let P := Transfer.proper σ
  obtain ⟨hp,he,hmc⟩ := Transfer.proper_data hσ
  let _ : IsFiniteMeasure P := hp
  obtain ⟨_,_,hPos,hMoment,hLoss,hCum,hTime⟩ := data.critical hMass
  refine ⟨?_,hp,?_,hPos,hMoment,article_reciprocal_coefficient hLoss,hLoss,hCum,hTime,
    (original_canonical_density_of_physical_integrated s σ data).2.2 hMass⟩
  · have hχ : (∫ w,2/w ∂ρ)=1 := (s.susceptibility hI).2.symm.trans hMass
    calc
      articleS ρ 0 = ∫ w,2/w ∂ρ := by
        unfold articleS
        apply integral_congr_ae
        filter_upwards [s.positive_of_integrable hI] with w hw
        simp only [add_zero]
        field_simp [hw.ne']
      _ = 1 := hχ
  · intro x
    change charFun P x=(articlePi ρ (x^2):ℂ)
    rw [Transfer.char_even x (he x),hmc x,(removal ()).2 x,←original_canonical_self_axis s hI x]
    change ((articleS ρ (x^2)/(1+articleS ρ (x^2)*articleS ρ (x^2)):ℝ):ℂ)=_
    simp only [articlePi,pow_two]

/-- Quantifiers follow the article: one fixed Γ, then at each fixed β
the original random sample law converges weakly in disorder probability.
Only those deterministic fixed-β limits are sent to the cold limit. -/
structure ArticleRightAt
    (μ : ℝ→Measure PathP) [∀ r,IsProbabilityMeasure (μ r)]
    (Γ : ℝ) (ν : SpectrumP) : Prop where
  volume_then_cold : ∃ u : ℝ→SpectrumP,
    (∀ β : ℝ, 0<β →
      WeakInProb (fun n : ℕ=>bondLaw (n+1)) (fun n=>bondSpectrum (Nat.succ_pos n) Γ β) (u β)) ∧
      Tendsto u atTop (𝓝 ν)
  nonnegative_frequency : NonnegFreq ν
  physical_autocorrelation : ∀ t, (physicalLineLeast (μ Γ)).val t=Passive.line (ν : Measure ℝ) t
  density_dominated : (ν : Measure ℝ)≤ENNReal.ofReal (1/Real.pi) • (volume : Measure ℝ)
  density_exists : (ν : Measure ℝ) ≪ volume
  no_elastic : (ν : Measure ℝ) {0}=0
  hard_local_gap : PhysicalCapThreshold μ<Γ → ∃ g>0,(ν : Measure ℝ).support ⊆ Ici g
  critical : Γ=PhysicalCapThreshold μ →
    ∃ P : Measure ℝ, ∃ v : ℝ, ArticleCriticalAt ν (physicalLineLeast (μ Γ)).val P v

/-- Right/critical realization gate: genuine same-D finite-temperature
selection in the original model, not a canonical impurity assumption. -/
abbrev ArticleRightRealization
    (μ : ℝ→Measure PathP) [∀ r,IsProbabilityMeasure (μ r)] (prior : RateFamily μ) : Prop :=
  ∀ Γ≥PhysicalCapThreshold μ, OriginalR102PhysicalSignedStepSelection μ prior Γ

/-- Article §left realization gate. The supplied predicate identifies
the fixed-temperature, n-first, unmarked original strong-support
diagonal phases, not the one-site Picard iterates or an unselected trial.
This gate supplies the residual and its actual folded law together for
every such phase near the threshold. It claims neither existence nor
uniqueness of a phase and in particular assumes no positive elastic atom. -/
def ArticleLeftRealization
    (μ : ℝ→Measure PathP) [∀ r,IsProbabilityMeasure (μ r)] (prior : RateFamily μ)
    (originalPhase : ℝ→ℝ→SpectrumP→Prop) : Prop :=
  ∃ η>0, ∀ Γ : ℝ, ∀ hΓ : 1<Γ,
    PhysicalCapThreshold μ-η<Γ → Γ<PhysicalCapThreshold μ →
    ∀ β : ℕ→ℝ, ∀ hβ : ∀ n,0<β n, Tendsto β atTop atTop →
    ∀ ν : ℕ→SpectrumP, (∀ n,originalPhase Γ (β n) (ν n)) →
      ∃ r : ∀ n, ArticleLeft.Residual (μ Γ) (prior Γ (zero_lt_one.trans hΓ))
          (zero_lt_one.trans hΓ) (hβ n),
        ∀ n, Nonempty (ArticleLeft.FoldedSplit (r n).top (ν n))

/-- The last sentence of the article. A cofinal sequence of already
realized n-first phases enters before the cold limit. This is not a
deterministic low-field sample-limit or glass uniqueness claim. -/
def ArticleLeftConclusion
    (μ : ℝ→Measure PathP) [∀ r,IsProbabilityMeasure (μ r)]
    (originalPhase : ℝ→ℝ→SpectrumP→Prop) : Prop :=
  ∃ η>0, ∀ Γ : ℝ, 1<Γ → PhysicalCapThreshold μ-η<Γ → Γ<PhysicalCapThreshold μ →
    ∀ β : ℕ→ℝ, (∀ n,0<β n) → Tendsto β atTop atTop →
    ∀ ν : ℕ→SpectrumP, (∀ n,originalPhase Γ (β n) (ν n)) →
    ∀ φ : ℕ→ℕ, Tendsto φ atTop atTop → ∀ v : SpectrumP, Tendsto (ν ∘ φ) atTop (𝓝 v) →
      0<(v : Measure ℝ) {0}

private theorem article_right_of_realized_field
    (μ : ℝ→Measure PathP) [∀ r,IsProbabilityMeasure (μ r)] (prior : RateFamily μ)
    {Γ : ℝ} (hRate : PhysicalCapThreshold μ≤Γ)
    (hSelection : OriginalR102PhysicalSignedStepSelection μ prior Γ) :
    ∃ ν : SpectrumP, ArticleRightAt μ Γ ν := by
  obtain ⟨hRates,hLo,_,hΓ,s,σ,hOrig⟩ :=
    original_r102_physical_response_of_signed_steps μ prior hRate hSelection
  refine ⟨s.law,⟨?_,hOrig.actual_selected_spectra.nonnegative,s.lag,hOrig.density_bound,
    hOrig.absolutely_continuous,hOrig.actual_selected_spectra.no_elastic,
    (fun h => by
      obtain ⟨g,hg,hs,_⟩ := (hOrig.strictly_stable h).2
      exact ⟨g,hg,hs⟩),?_⟩⟩
  · obtain ⟨u,hFixed,hCold⟩ := hOrig.actual_selected_spectra.fixed_temperature
    exact ⟨u,fun β hb=>(hFixed β hb).2.2.1,hCold⟩
  · intro hCrit
    have hOne : 1<Γ := (by norm_num : (1:ℝ)<150069/100000).trans (hLo.trans_le hRate)
    have hC : CappedPhysicalLine (μ Γ) := (show Γ∈PhysicalCapRates μ by
      rw [hRates]
      exact hRate).2
    obtain ⟨s',σ',hσ',hσPos,rem,d⟩ := original_capped_canonical_gap_integrated (prior Γ hΓ) hOne hC
    let _ : IsFiniteMeasure σ' := hσ'
    have hSame : s.law=s'.law := cold_actual_measure_same_as_source hOrig.actual_selected_spectra.nonnegative
      s'.nonneg hOrig.actual_selected_spectra.laplace (funext s'.lag)
    have hm := (hOrig.critical hCrit).1
    rw [hSame]
    exact ⟨_,_,article_critical_of_matched_proper s' σ' hσPos hC.1 hm rem d⟩

private theorem article_left_of_realization
    (μ : ℝ→Measure PathP) [∀ r,IsProbabilityMeasure (μ r)] (prior : RateFamily μ)
    {originalPhase : ℝ→ℝ→SpectrumP→Prop} (h : ArticleLeftRealization μ prior originalPhase) :
    ArticleLeftConclusion μ originalPhase := by
  obtain ⟨η,hη,hGate⟩ := h
  refine ⟨η,hη,?_⟩
  intro Γ hΓ hNear hLeft β hβ hCold ν hOrig φ hφ v hWeak
  obtain ⟨phase,hSplit⟩ := hGate Γ hΓ hNear hLeft β hβ hCold ν hOrig
  exact ArticleLeft.original_folded_cold_elastic_of_article_accumulation μ prior hΓ hLeft β hβ hCold
    phase ν (fun n => Classical.choice (hSplit n)) φ hφ v hWeak

/-- Standalone article theorem, conditional on two separate original-model
phase-realization statements. No book-only edge prefactor, detuning,
elastic onset coefficient, or pointwise density is added. -/
theorem original_standalone_article_of_realizations
    (μ : ℝ→Measure PathP) [∀ r,IsProbabilityMeasure (μ r)] (prior : RateFamily μ)
    (originalPhase : ℝ→ℝ→SpectrumP→Prop)
    (right : ArticleRightRealization μ prior)
    (left : ArticleLeftRealization μ prior originalPhase) :
    let θ := PhysicalCapThreshold μ
    1<θ ∧ θ<2 ∧
    (∀ Γ≥θ,∃ ν : SpectrumP, ArticleRightAt μ Γ ν) ∧
    ArticleLeftConclusion μ originalPhase := by
  obtain ⟨_,hLo,hHi,_,_⟩ := original_canonical_sharp_threshold_complete μ prior
  exact ⟨(by norm_num : (1:ℝ)<150069/100000).trans hLo,
    hHi.trans (by norm_num),fun Γ hΓ=>article_right_of_realized_field μ prior hΓ (right Γ hΓ),
    article_left_of_realization μ prior left⟩

end SK

#print axioms SK.original_standalone_article_of_realizations
