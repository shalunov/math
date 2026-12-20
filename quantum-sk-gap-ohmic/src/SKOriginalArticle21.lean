module

public import SKArticle21
public import SKR102OriginalConcreteRateEndpoint

@[expose] public section


noncomputable section
open MeasureTheory Marked SKCold
namespace SK

/-- The threshold for the original unit-block telegraph prior and its
rate dilations.  Both sides refer to the same physical cap threshold. -/
theorem gap_ohmic_dichotomy :
    let θ := PhysicalCapThreshold originalTelegraphRateMeasure
    1 < θ ∧ θ < 2 ∧
      (∀ Γ ≥ θ, ∃ ν : SpectrumP, ArticleRightAt originalTelegraphRateMeasure Γ ν) ∧
      ArticleLeftConclusion originalTelegraphRateMeasure OriginalArticleStrongPhase :=
  original_gap_ohmic_of_rate_family originalTelegraphRateMeasure original_telegraph_rate_family

end SK
end
