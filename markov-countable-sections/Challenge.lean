module

public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import Mathlib.MeasureTheory.Measure.Real

public section

/-!
# Borel graph tests for Markov kernels on countable sections

Write Aₓ for the vertical section of a relation A at x. Assume each Aₓ is countable,
but do not assume A is jointly Borel. The condition that every Borel function g
has a Borel set of inputs x with g(x) in Aₓ is equivalent to Borel measurability of
x ↦ κ(x, Aₓ) for every Markov kernel κ from the real line to itself.

Measurability uses the usual Borel structures. The kernel values are extended
nonnegative reals, finite and at most one. No base measure or exceptional set
of inputs is involved. The conclusion does not assert that A is Borel.

Adapted from the countable-section part of Left to Solve PR #256565.
Credit: @shalunov. The original reduction also treats other questions not used here.
-/

namespace CountableSections

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- For a relation with countable vertical sections, the preimage along every
Borel graph is Borel if and only if every Borel probability kernel assigns
a Borel measurable mass to the varying section. -/
theorem graph_iff_kernel_of_countable {A : Set (ℝ × ℝ)}
    (hc : ∀ x : ℝ, {y : ℝ | (x, y) ∈ A}.Countable) :
    (∀ g : ℝ → ℝ, Measurable g → MeasurableSet {x : ℝ | (x, g x) ∈ A}) ↔
    (∀ κ : Kernel ℝ ℝ, IsMarkovKernel κ →
      Measurable fun x : ℝ => κ x {y : ℝ | (x, y) ∈ A}) := by
  sorry

end CountableSections
