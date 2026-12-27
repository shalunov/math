import IU13BKhezeli

/-!
The last two consequences in §13.B.1 from the usual real-line version of the
continuous graph test. The quantifier over Markov kernels is written in the
same eventwise form as `IU13B.Khezeli.kernel_graph_test`. The actual Dirac
family and the injective projection argument are supplied by that module.
-/

namespace IU13B.Consequences
open Set MeasureTheory

def RealBT : Prop :=
  ∀ A : Set (ℝ × ℝ), (∀ x : ℝ, MeasurableSet {y | (x,y) ∈ A}) →
    (∀ g : ℝ → ℝ, Continuous g → MeasurableSet {x | (x,g x) ∈ A}) →
    MeasurableSet A

def KernelAssertion : Prop :=
  ∀ A : Set (ℝ × ℝ), (∀ x : ℝ, MeasurableSet {y | (x,y) ∈ A}) →
    (∀ μ : ℝ → Measure ℝ, (∀ x, μ x univ = 1) →
      (∀ S : Set ℝ, MeasurableSet S → Measurable fun x => μ x S) →
      Measurable fun x => μ x {y | (x,y) ∈ A}) →
    MeasurableSet A

def TotalAssertion : Prop :=
  ∀ f : ℝ → ℝ, (∀ g : ℝ → ℝ, Measurable g → MeasurableSet {x | f x = g x}) →
    Measurable f

/-- A single real-line graph-test principle gives both Borel conclusions. -/
theorem line_consequences (bt : RealBT) : KernelAssertion ∧ TotalAssertion := by
  constructor
  · intro A hs kernels
    exact bt A hs fun g hg => Khezeli.kernel_graph_test A hs kernels g hg.measurable
  · intro f coincidence
    apply Khezeli.of_measurable_graph
    apply bt
    · intro x
      simpa only [Set.mem_ofPred_eq, eq_comm (a := f x), ofPred_eq_eq_singleton] using
        measurableSet_singleton (f x)
    · intro g hg
      exact coincidence g hg.measurable

end IU13B.Consequences
