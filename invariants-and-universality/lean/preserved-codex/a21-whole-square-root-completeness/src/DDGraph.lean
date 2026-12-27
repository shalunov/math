import DDLarge

/-! Any measurable reversal gives actual legal odd comparisons, at every
fixed quotient and all sufficiently large stages. The compared parent
rows may have any relative displacement in a full turn of the target. -/
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel DualGauge Decoration
open scoped Classical

variable (T : Trees) (e : Tolerances)

def parentPair (x y : Tape Letter) (n : ℕ) (j k : Row T (n+1)) :=
  ∃ a b : ℤ, a ≤ 0 ∧ 0 < a+widthAt T e (n+1) ∧ cover a b (widthAt T e (n+1)) ∧
    occurs x a (twisted T e (n+1) j) ∧ doubled y b (twisted T e (n+1) k)

theorem reversal_comparisons [MeasurableSpace Letter] [BorelSpace Letter]
    {μ : Measure (Tape Letter)} [IsProbabilityMeasure μ] {R : Tape Letter → Tape Letter}
    (hs : MeasurePreserving step μ μ) (hr : AEMeasurable R μ)
    (he : ∀ᵐ x ∂μ, R (step x) = back (R x)) :
    ∀ᵐ x ∂μ, ∀ t, ∀ᶠ n in atTop, ∃ h : t+1 ≤ Variable.rank T n,
      ∀ j k : Row T (n+1), parentPair T e x (R x) n j k →
        ∃ g, present T n t g ∧ parity g = 1 ∧ responds T h j k g := by
  filter_upwards [reversal_forecasts hs hr he] with x hx
  intro t
  obtain ⟨δ,hd,hu⟩ := phase_separation T e t
  obtain ⟨C,hC⟩ := hx (δ/1152) (by positivity)
  filter_upwards [eventually_ge_atTop (max 2 (born T (t+1))),eventual_rank T (t+1),
    short_late T e C,ticks_late T e hd] with n hn h h₁ h₂
  refine ⟨h,?_⟩
  rintro j k ⟨a,b,ha,ha',hc,hj,hk⟩
  exact one_period T e hd hu hn h h₁ j k hj hk hc h₂ (at_origin hC ha ha')

end ToralAbC.Nested.Descent.Shift.Paired
