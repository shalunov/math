module

public import SKPass16OriginalUnmarkedLeftJoin
public import SKArticleLeftPass16

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Set Marked
open scoped ENNReal Classical
namespace SK
open SKCold

/-- The sole outstanding right input at the checked Pass 16 article
join. It must refer to the literal finite-circle profile at each capped
field and fixed positive temperature. Equality of two representatives of
that profile is enough; matching unrelated minimizers is not. -/
abbrev Pass16CanonicalSecantFamily
    (μ : ℝ→Measure PathP) [∀ r,IsProbabilityMeasure (μ r)]
    (prior : RateFamily μ) : Prop :=
  ∀ Γ≥PhysicalCapThreshold μ, ∀ hΓ : 0<Γ, ∀ β : ℝ, ∀ hb : 0<β,
    ∃ D : Kern,
      (fun y : ℝ×ℝ=>physicalCircleDepthSup (prior Γ hΓ) hΓ β |β*y.1-β*y.2|) =ᵐ[clock2] D ∧
      SecantUpper Γ hb D

/-- Pure receiver for the original same-D signed-step gate, without
any further selection or a regularity premise on the chosen family. -/
theorem article_right16_of_canonical_secants
    (μ : ℝ→Measure PathP) [∀ r,IsProbabilityMeasure (μ r)]
    (prior : RateFamily μ) (secants : Pass16CanonicalSecantFamily μ prior) :
    ArticleRightRealization μ prior := by
  intro Γ hRate
  refine ⟨?_⟩
  intro hΓ β hb
  obtain ⟨D,rep,opt,touch,left⟩ := unmarked_left16 μ prior Γ hRate hΓ β hb
  obtain ⟨E,rep',upper⟩ := secants Γ hRate hΓ β hb
  have e : E=D := Lp.ext (rep'.symm.trans rep)
  exact ⟨D,rep,opt,touch,left,e ▸ upper⟩

/-- Receive only the true same-circle SecantUpper family; use the
standalone article's own phase predicate and frozen checked upper/lower
consumers unchanged. This conditional theorem supplies no right proof. -/
theorem original_standalone_article16_of_canonical_secants
    (μ : ℝ→Measure PathP) [∀ r,IsProbabilityMeasure (μ r)]
    (prior : RateFamily μ) (secants : Pass16CanonicalSecantFamily μ prior) :
    let θ := PhysicalCapThreshold μ
    1<θ ∧ θ<2 ∧
    (∀ Γ≥θ,∃ ν : SpectrumP, ArticleRightAt μ Γ ν) ∧
    ArticleLeftConclusion μ OriginalArticleStrongPhase :=
  original_standalone_article_of_realizations μ prior OriginalArticleStrongPhase
    (article_right16_of_canonical_secants μ prior secants) (original_left_strong_support_realization μ prior)

end SK

#print axioms SK.article_right16_of_canonical_secants
#print axioms SK.original_standalone_article16_of_canonical_secants
