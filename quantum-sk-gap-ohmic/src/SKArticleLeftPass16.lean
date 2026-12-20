module

public import SKLFamily
public import SKArticleLeftStrongSupport

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Set ProbabilityTheory Marked
open scoped ENNReal Classical
namespace SK
open SKCold

/-- Pass16's original sampled bound supplies the accepted strong-support
receiver at every positive Γ and β, with the same diagonal projection,
admissible scalar law, and original zero-mark contact. -/
theorem original_article_strong_phase16 {μ : Measure PathP}
    [IsProbabilityMeasure μ] {Γ β : ℝ} (prior : RateP Γ μ)
    (hΓ : 0<Γ) (hb : 0<β) {law : SpectrumP}
    (actual : OriginalArticleStrongPhase Γ β law) :
    ∃ r : ArticleLeft.Residual μ prior hΓ hb,Nonempty (ArticleLeft.FoldedSplit r.top law) :=
  ArticleLeft.original_article_left_packets_of_strong_phase prior hΓ hb actual
    (fun h j=>original_sampled_caps hΓ hb h j)

/-- Literal left realization of the standalone article; no caller-supplied
sampled cap, support closure, scalar price contact, or phase residual. -/
theorem original_left_strong_support_realization (μ : ℝ→Measure PathP)
    [∀ r,IsProbabilityMeasure (μ r)] (prior : RateFamily μ) :
    ArticleLeftRealization μ prior OriginalArticleStrongPhase :=
  ArticleLeft.original_article_left_realization_of_sampled_caps μ prior
    ⟨1,one_pos,fun _ hg _ _ _ hb _ _ _ a j=>original_sampled_caps (zero_lt_one.trans hg) hb a j⟩

/-- The actual below-threshold half of the standalone article, taken in the
printed order. Every existing weak accumulation of genuine volume-first
strong-support phases has positive mass at zero. No right-side realization,
uniqueness, assumed atom, or inferred existence of a cold limit enters. -/
theorem original_standalone_article_left16 (μ : ℝ→Measure PathP)
    [∀ r,IsProbabilityMeasure (μ r)] (prior : RateFamily μ) :
    ArticleLeftConclusion μ OriginalArticleStrongPhase := by
  obtain ⟨ε,hε,hGate⟩ := original_left_strong_support_realization μ prior
  refine ⟨ε,hε,?_⟩
  intro Γ hΓ hNear hLeft β hβ hCold ν hOrig φ hφ v hWeak
  obtain ⟨phase,hSplit⟩ := hGate Γ hΓ hNear hLeft β hβ hCold ν hOrig
  exact ArticleLeft.original_folded_cold_elastic_of_article_accumulation μ prior hΓ hLeft β hβ hCold
    phase ν (fun n=>Classical.choice (hSplit n)) φ hφ v hWeak

end SK

#print axioms SK.original_sampled_caps
#print axioms SK.original_article_strong_phase16
#print axioms SK.original_left_strong_support_realization
#print axioms SK.original_standalone_article_left16

