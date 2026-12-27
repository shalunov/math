import DDRowCount
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel DualGauge Decoration
open scoped Classical


variable (T : Trees) (e : Tolerances)

section
variable [MeasurableSpace Letter] [BorelSpace Letter]

theorem level_paths {μ : ProbabilityMeasure (Tape Letter)} {φ : ℕ → ℕ}
    {j : ∀ n, Row T n} (hp : StrictMono φ)
    (hl : Tendsto (levels T e j ∘ φ) atTop (𝓝 μ)) :
    ∀ᵐ x ∂(μ : Measure (Tape Letter)), paths T e x := by
  apply limit_paths T e hl
  intro N h
  filter_upwards [hp.tendsto_atTop.eventually (eventually_ge_atTop (max N h))] with i hi
  exact level_bound T e j (le_trans (le_max_left _ _) hi) (le_trans (le_max_right _ _) hi)

theorem stationary_paths (j : ∀ n, Row T n) :
    ∃ μ : ProbabilityMeasure (Tape Letter),
      MeasurePreserving step (μ : Measure (Tape Letter)) (μ : Measure (Tape Letter)) ∧
      (∀ᵐ x ∂(μ : Measure (Tape Letter)), paths T e x) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (levels T e j ∘ φ) atTop (𝓝 μ) := by
  obtain ⟨μ,hs,φ,hφ,hl⟩ := limit_law T e j
  exact ⟨μ,hs,level_paths T e hφ hl,φ,hφ,hl⟩

end

local instance : MeasurableSpace Letter := borel Letter
local instance : BorelSpace Letter := ⟨rfl⟩

theorem stationary_obstruction :
    ∃ μ : Measure (Tape Letter), IsProbabilityMeasure μ ∧
      MeasurePreserving step μ μ ∧ (∀ᵐ x ∂μ, paths T e x) ∧
      ∀ R : Tape Letter → Tape Letter, AEMeasurable R μ → μ.map R = μ →
        (∀ᵐ x ∂μ, R (step x) = back (R x)) → HasBranch T := by
  obtain ⟨μ,hs,ht,_⟩ := stationary_paths T e (zeroRows T)
  exact ⟨μ,inferInstance,hs,ht,fun _ => reversal_implies_branch T e hs ht⟩


end ToralAbC.Nested.Descent.Shift.Paired
