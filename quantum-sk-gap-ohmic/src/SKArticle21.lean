module

public import SKThermal20
public import SKR102OriginalActualRootedGaugeFinal
public import SKPass16SameCanonicalSecantReceiver

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Set Marked
open scoped Classical ENNReal Topology

namespace SK
open SKCold Slab19

/-- A cofinal set in the auxiliary strengths is taken at each fixed
positive probe strength. The retained sample determines the total mark. -/
def ArticleCofinalStatic (μ : ℝ→Measure PathP) [∀ r, IsProbabilityMeasure (μ r)] : Prop :=
  ∀ Γ ≥ PhysicalCapThreshold μ, ∀ hg : 0<Γ, ∀ β : ℝ, ∀ hb : 0<β,
    ∀ w>0, ∃ᶠ u : ℝ in 𝓝[>] 0, ∃ᶠ α : ℝ in 𝓝[>] 0,
      ∃ s : Sampled hg hb u w α, RayPhysicalStatic Γ β s.mark

theorem article_cofinal_of_summable (μ : ℝ→Measure PathP) [∀ r, IsProbabilityMeasure (μ r)]
    (fixed : ∀ Γ ≥ PhysicalCapThreshold μ, 0<Γ → ∀ β : ℝ, ∀ hb : 0<β,
      ∀ a f : ℕ→ℝ, (∀ k,0<a k) → (∀ k,0<f k) → Summable a →
        RayPhysicalStatic Γ β (∑' k,a k • probeMark hb (f k))) :
    ArticleCofinalStatic μ := by
  intro Γ g hg β hb w hw
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with u hu
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with α ha
  let s := Slab19.sample hg hb (show 0<u from hu) hw (show 0<α from ha)
  obtain ⟨a,f,_,_,p,q,r,_,e⟩ := Slab19.marked_series hb hw (show 0<u from hu) s.harm
  exact ⟨s,by simpa only [e,Sampled.mark] using fixed Γ g hg β hb a f p q r⟩

/-- Identify the canonical dyad pointwise in the parameters before
the cofinal argument selects the right secant. -/
theorem canonical_secants_of_cofinal_static
    (μ : ℝ→Measure PathP) [∀ r, IsProbabilityMeasure (μ r)]
    (prior : RateFamily μ) (static : ArticleCofinalStatic μ) :
    Pass16CanonicalSecantFamily μ prior := by
  obtain ⟨rates,lo,_,_,_⟩ := original_canonical_sharp_threshold_complete μ prior
  intro Γ hRate hg β hb
  let C := physicalCircleDepthSup (prior Γ hg) hg β
  have hΓ1 : 1 < Γ :=
    (by norm_num : (1:ℝ) < 150069/100000).trans (lo.trans_le hRate)
  have hr : Γ∈PhysicalCapRates μ := by rw [rates]; exact hRate
  have hCap : CappedPhysicalLine (μ Γ) := hr.2
  obtain ⟨D,hRep,_hOpt,_touch,_left⟩ := unmarked_left16 μ prior Γ hRate hg β hb
  obtain ⟨E,hDyad,hAbs,hFixed⟩ :=
    original_literal_rateP_circle_marked_kernel (prior Γ hg) hg hb
      (originalReplayFreeClockNormalization hg.le hb)
  have e : E=D := Lp.ext (hAbs.symm.trans hRep)
  subst E
  obtain ⟨hCont,hPer,hEven,hNonneg,hBound⟩ :=
    original_literal_circle_true_periodic_even (prior Γ hg) hg hb
  have ref : RayClock β C D 1 :=
    ⟨hCont.measurable,hPer,hEven,fun t=>⟨hNonneg t,(abs_le.mp (hBound t)).2⟩,hDyad⟩
  have hMark : r102OrdinaryMark β D = ringField β 1 D := by
    unfold r102OrdinaryMark ringField circleScale
    congr 1
    ring
  have base : r102RingCov Γ β (r102OrdinaryMark β D) =ᵐ[clock2] r102CircleDyad β C := by
    rw [hMark]
    exact hFixed.trans hDyad.symm
  obtain ⟨_,_,_,_,_,_,_,hCircle,_,_,_⟩ :=
    (original_capped_canonical_cold_at (prior Γ hg) hΓ1 hCap).canonical
  have hχ : (∫ t in 0..β,C t)<1 := by
    dsimp only [C]
    rw [original_canonical_circle_ordinary_mass (prior Γ hg) hg hb]
    exact hCircle β hb
  exact ⟨D,hRep,secant_of_cofinal_static hg hb ref base hχ (static Γ hRate hg β hb)⟩

theorem article_cofinal_static (μ : ℝ → Measure PathP) [∀ r, IsProbabilityMeasure (μ r)] :
    ArticleCofinalStatic μ := by
  apply article_cofinal_of_summable
  intro Γ _ hg β hb a f ha hf haSum
  apply Slab18.r102_original_ray_physical_static_positive_modes hg.le hb a f ha hf
  refine haSum.of_norm_bounded fun i => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ha i)]
  exact mul_le_of_le_one_right (ha i).le (probe_cap hb (f i))

theorem original_canonical_right_secants
    (μ : ℝ → Measure PathP) [∀ r, IsProbabilityMeasure (μ r)] (prior : RateFamily μ) :
    Pass16CanonicalSecantFamily μ prior :=
  canonical_secants_of_cofinal_static μ prior (article_cofinal_static μ)

/-- The volume limit in ArticleRightAt is taken for each fixed positive β.
The left conclusion runs over existing accumulations of strong-support phases. -/
theorem original_gap_ohmic_of_rate_family
    (μ : ℝ → Measure PathP) [∀ r, IsProbabilityMeasure (μ r)] (prior : RateFamily μ) :
    let θ := PhysicalCapThreshold μ
    1 < θ ∧ θ < 2 ∧
    (∀ Γ ≥ θ, ∃ ν : SpectrumP, ArticleRightAt μ Γ ν) ∧
    ArticleLeftConclusion μ OriginalArticleStrongPhase :=
  original_standalone_article16_of_canonical_secants μ prior
    (original_canonical_right_secants μ prior)

end SK
end
