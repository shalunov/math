module

public import Mathlib

public section

/-!
# Anticoncentration for a Gaussian walk with state-dependent step sizes

On any probability space let the innovations be independent standard normal variables.
Starting at zero, take each Gaussian step with standard deviation given by a single
fixed Borel function of the current position, taking values in [1,2]. The probability
of being in [-1,1] at time N is at most C / √N for every positive integer N.
One constant works simultaneously for all spaces, innovations and such functions.

The statement follows the one-dimensional question of Sudharsan Rajendiran
(https://mathoverflow.net/questions/476168) and the Lean statement in Left to Solve.
The index zero innovation is present but unused. No continuity or spatial
regularity beyond Borel measurability is required.
-/

namespace GaussianAnticoncentration

/-- The walk X_0 = 0, X_{n+1} = X_n + σ(X_n) Y_{n+1}. -/
@[expose] noncomputable def X {Ω : Type} (σ : ℝ → ℝ) (Y : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun ω => X σ Y n ω + σ (X σ Y n ω) * Y (n + 1) ω

/-- Uniform interval anticoncentration for a walk started at the origin. -/
theorem main :
    ∃ C : ℝ, ∀ (Ω : Type) [MeasureTheory.MeasureSpace Ω]
      [MeasureTheory.IsProbabilityMeasure (MeasureTheory.volume : MeasureTheory.Measure Ω)]
      (Y : ℕ → Ω → ℝ),
      ProbabilityTheory.iIndepFun Y (MeasureTheory.volume : MeasureTheory.Measure Ω) →
      (∀ j, (MeasureTheory.volume : MeasureTheory.Measure Ω).map (Y j) =
        ProbabilityTheory.gaussianReal 0 1) →
      ∀ σ : ℝ → ℝ, Measurable σ → (∀ x, σ x ∈ Set.Icc (1 : ℝ) 2) →
      ∀ N : ℕ, 1 ≤ N →
        (MeasureTheory.volume : MeasureTheory.Measure Ω)
          {ω | X σ Y N ω ∈ Set.Icc (-1 : ℝ) 1} ≤ ENNReal.ofReal (C / Real.sqrt N) := by
  sorry

end GaussianAnticoncentration
