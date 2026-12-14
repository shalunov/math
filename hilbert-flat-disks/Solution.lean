module

public import FlatDisks.Compact

/-!
# A uniformly 2-rectifiable obstruction to Hilbert dimension reduction

This proof of Theorem 1.1 uses a variant of the construction in v1.
The stretch argument, local area estimates, finite obstructions and
compact assembly are in the FlatDisks modules imported above.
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
  choose F h using placed_exists
  refine ⟨attach (plate 1 1) F,plane,Real.pi/4 * 10000,
    Placed.compact h,by positivity,?_,rule_out (Placed.noBL h)⟩
  intro x hx r hr hd
  refine ⟨Placed.disk h hx hr hd,?_⟩
  rw [mul_assoc (Real.pi/4), ENNReal.ofReal_mul (by positivity : 0 ≤ Real.pi/4)]
  exact mul_le_mul_right ((Placed.forest h).localBound x hr).bound _

end FlatDisks
