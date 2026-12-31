import Lipecki2015.Action
noncomputable section
open MeasureTheory Set Function Filter Topology
open scoped ENNReal NNReal
open InvariantsAndUniversality.MeasureGeometry InvariantsAndUniversality.StatisticalExperiments Phi26
namespace Lipecki2015
set_option maxHeartbeats 500000
variable {S X Y : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [MeasurableSpace S] [BorelSpace S] [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]
set_option maxSynthPendingDepth 5

variable {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [μ.Regular]
  {b : X → ℝ≥0∞} {p : C(S,X)} [TopologicalSpace Y]
  {P Q : Y → Measure S} [∀ i, IsFiniteMeasure (P i)] [∀ i, IsFiniteMeasure (Q i)]
  (h : Change μ ν b) (m : ∀ i, (P i).map p = μ)
  (e : ∀ i, Q i = (P i).withDensity (b ∘ p))

def star (v : Measure S) [IsFiniteMeasure v] : WeakDual ℝ C(S,ℝ) :=
  StrongDual.toWeakDual (radonIntegralDual v)

include h m e

theorem Change.strong (c : Continuous fun i => radonIntegralDual (P i)) :
    Continuous fun i => radonIntegralDual (Q i) :=
  h.continuous_action m e (ContinuousLinearMap.id ℝ _) fun g => (action g).continuous.comp c

theorem Change.weak (c : Continuous fun i => radonBanachWeak (P i)) :
    Continuous fun i => radonBanachWeak (Q i) := by
  apply WeakBilin.continuous_of_continuous_eval (topDualPairing ℝ (Dual S)).flip
  intro L
  apply h.continuous_action m e L
  intro g
  exact (WeakBilin.eval_continuous (topDualPairing ℝ (Dual S)).flip
    (L.comp (action g))).comp c

theorem Change.weakStar (c : Continuous fun i => star (P i)) :
    Continuous fun i => star (Q i) := by
  apply WeakDual.continuous_of_continuous_eval
  intro k
  apply h.continuous_action m e (ContinuousLinearMap.apply ℝ ℝ k)
  intro g
  exact (WeakDual.eval_continuous (g * k)).comp c

theorem Change.topologies [ν.Regular] :
    (Continuous (fun i => radonIntegralDual (P i)) ↔ Continuous fun i => radonIntegralDual (Q i)) ∧
    (Continuous (fun i => radonBanachWeak (P i)) ↔ Continuous fun i => radonBanachWeak (Q i)) ∧
    (Continuous (fun i => star (P i)) ↔ Continuous fun i => star (Q i)) := by
  have q : ∀ i, (Q i).map p = ν := by
    intro i
    rw [e]
    exact h.marginal p.continuous.measurable (m i)
  have r : ∀ i, P i = (Q i).withDensity (b⁻¹ ∘ p) := by
    intro i
    rw [e,h.undo p.continuous.measurable (m i)]
  exact ⟨⟨h.strong m e,h.symm.strong q r⟩,⟨h.weak m e,h.symm.weak q r⟩,
    ⟨h.weakStar m e,h.symm.weakStar q r⟩⟩
end Lipecki2015
