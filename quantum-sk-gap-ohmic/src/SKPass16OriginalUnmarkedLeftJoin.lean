module

public import SKLFamily
public import SKR102OriginalAttachedMidpointFamily

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Set ProbabilityTheory Marked
open scoped ENNReal Classical
namespace SK
open SKCold ScalarCascade

theorem attached_midpoint_family16 (Γ β : ℝ) (hΓ : 0 < Γ) (hb : 0 < β) :
    OriginalR102AttachedMidpointAt Γ β hΓ hb :=
  original_attached_midpoint Γ β hΓ hb

theorem unmarked_left16 (μ : ℝ → Measure PathP) [∀ r, IsProbabilityMeasure (μ r)]
    (prior : RateFamily μ) :
    ∀ Γ ≥ PhysicalCapThreshold μ, ArticleRightUnmarkedLeftAt μ prior Γ :=
  original_article_unmarked_left_of_capped_midpoint_family μ prior
    (fun Γ _ hΓ β hb => attached_midpoint_family16 Γ β hΓ hb)

end SK
#check SK.attached_midpoint_family16
#print axioms SK.attached_midpoint_family16
#check SK.unmarked_left16
#print axioms SK.unmarked_left16
