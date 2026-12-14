module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Statement of the flat-disks theorem

This is Theorem 1.1 of *A uniformly 2-rectifiable obstruction to Hilbert
dimension reduction*, v1. The challenge uses only Mathlib vocabulary.
The linear isometry E parametrizes the common plane; z can depend on x
and r, and need not equal x. The placeholder here is the challenge;
the checked proof is in Solution.
-/

@[expose] public section

noncomputable section
open scoped lp ENNReal
open MeasureTheory Set
namespace FlatDisks

/-- Theorem 1.1. A compact subset of real Hilbert space with proportional
parallel disks at every location and scale and a quadratic upper area
bound, yet no bi-Lipschitz embedding into a finite-dimensional normed space.
The factor π/4 converts Mathlib's diameter-squared Hausdorff measure to
the conventional normalization in dimension two. -/
theorem flat_disks :
    letI : MeasurableSpace ↥(ℓ²(ℕ, ℝ)) := borel _
    letI : BorelSpace ↥(ℓ²(ℕ, ℝ)) := ⟨rfl⟩
    ∃ (X : Set ↥(ℓ²(ℕ, ℝ))) (E : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] ↥(ℓ²(ℕ, ℝ))) (C : ℝ),
      IsCompact X ∧ 0 < C ∧
      (∀ x ∈ X, ∀ r : ℝ, 0 < r → r ≤ Metric.diam X →
        (∃ z : ↥(ℓ²(ℕ, ℝ)), ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ≤ r/20 →
          z + E v ∈ X ∩ Metric.closedBall x r) ∧
        ENNReal.ofReal (Real.pi/4) * μH[2] (X ∩ Metric.closedBall x r) ≤
          ENNReal.ofReal (C*r^2)) ∧
      (∀ (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z],
        ∀ (f : X → Z) (K L : NNReal), LipschitzWith K f → AntilipschitzWith L f → False) := by
  sorry

end FlatDisks
