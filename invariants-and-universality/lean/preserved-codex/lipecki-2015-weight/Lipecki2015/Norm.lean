import Lipecki2015.Variation
noncomputable section
open MeasureTheory Set Function Filter Topology
open scoped ENNReal NNReal
open InvariantsAndUniversality.MeasureGeometry InvariantsAndUniversality.StatisticalExperiments Phi26
namespace Lipecki2015
set_option maxHeartbeats 500000
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {μ ν : Measure X} {p : S → X} {b : X → ℝ≥0∞} {v w : Measure S}

variable [TopologicalSpace Y] {P Q : Y → Measure S} [∀ i, IsFiniteMeasure (P i)]
    [∀ i, IsFiniteMeasure (Q i)]

def NormContinuous (P : Y → Measure S) [∀ i, IsFiniteMeasure (P i)] : Prop :=
  ∀ y, Tendsto (fun i => ((P i).toSignedMeasure - (P y).toSignedMeasure).totalVariation univ)
    (𝓝 y) (𝓝 0)

theorem Change.norm [IsFiniteMeasure ν] (h : Change μ ν b) (hp : Measurable p)
    (m : ∀ i, (P i).map p = μ) (e : ∀ i, Q i = (P i).withDensity (b ∘ p))
    (c : NormContinuous P) : NormContinuous Q := by
  intro y
  rw [ENNReal.tendsto_nhds_zero]
  intro ε he
  have he' := ENNReal.half_pos he.ne'
  obtain ⟨n,hn⟩ := ((ENNReal.tendsto_nhds_zero.mp (tail_zero h.measurable h.int))
    _ (ENNReal.half_pos he'.ne')).exists
  have t := ENNReal.Tendsto.const_mul (c y) (Or.inr (ENNReal.natCast_ne_top n))
  rw [mul_zero] at t
  filter_upwards [ENNReal.tendsto_nhds_zero.mp t _ he'] with i hi
  rw [variation_eq,e,e]
  rw [variation_eq] at hi
  calc
    _ ≤ (tail μ b n + n * (P i - P y) univ) + (tail μ b n + n * (P y - P i) univ) :=
      add_le_add (sub_bound hp (m i) h.measurable h.int n) (sub_bound hp (m y) h.measurable h.int n)
    _ = tail μ b n + tail μ b n + n * ((P i - P y) univ + (P y - P i) univ) := by
      rw [mul_add,add_add_add_comm]
    _ ≤ ε / 2 / 2 + ε / 2 / 2 + ε / 2 := add_le_add (add_le_add hn hn) hi
    _ = ε := by rw [ENNReal.add_halves,ENNReal.add_halves]

theorem Change.norm_iff [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : Change μ ν b)
    (hp : Measurable p) (m : ∀ i, (P i).map p = μ)
    (e : ∀ i, Q i = (P i).withDensity (b ∘ p)) : NormContinuous P ↔ NormContinuous Q := by
  refine ⟨h.norm hp m e,h.symm.norm hp ?_ ?_⟩
  · intro i
    rw [e]
    exact h.marginal hp (m i)
  · intro i
    rw [e,h.undo hp (m i)]

end Lipecki2015
