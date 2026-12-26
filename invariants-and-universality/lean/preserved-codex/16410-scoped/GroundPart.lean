import GroupUniversality
import OmittedMetricWeightExact

/-!
The abstract positive implication used in §16.4.10 (lines 3779–3784).
The metric host already constructed in GroupUniversality receives every
discrete group. Its underlying cardinal is determined by its exact weight
and the bound on countable sequences, also at singular cardinals.
-/

set_option autoImplicit false
set_option warningAsError true

universe u

namespace InvariantsUniversality.OmittedGroup

open scoped Cardinal
open FamilyLeftCompletion ModelHistory

/-- One abstract group of size κ receiving all groups of size at most κ. -/
def ExistsUniversalAbstract (κ : Cardinal.{u}) : Prop :=
  ∃ (H : Type u) (h : Group H), letI := h
    #H = κ ∧ ∀ (G : Type u) [Group G], #G ≤ κ → ∃ f : G →* H, Function.Injective f

theorem existsUniversalAbstract_of_power {κ : Cardinal.{u}}
    (hκ : ℵ₀ < κ) (hpow : (2 : Cardinal) ^< κ = κ) (hseq : κ ^ ℵ₀ = κ) :
    ExistsUniversalAbstract κ := by
  obtain ⟨H, gH, mH, _, _, hW, hExact, hUniv⟩ := metricUniversal_exact_weight hκ hpow
  let : Group H := gH
  let : MetricSpace H := mH
  have upper : #H ≤ κ := by
    obtain ⟨B, hB, hb⟩ := hW
    exact (Metric.metrizable_card_of_small_basis (X := H) ⟨B, hb, hB⟩).trans_eq hseq
  have lower : κ ≤ #H := by
    have basis : WeightBound H (max ℵ₀ #H) :=
      rationalBox_weight (oneMetricGauge_inducing.{u,u} H) denseRange_id
        le_rfl (le_max_left _ _) Cardinal.mk_le_aleph0 (le_max_right _ _)
    exact (le_max_iff.mp (hExact _ basis)).resolve_left hκ.not_ge
  refine ⟨H, gH, upper.antisymm lower, ?_⟩
  intro G _ hG
  let : MetricSpace G := unitDiscreteMetric G
  let : DiscreteTopology G := ⟨unitDiscreteMetric_topology G⟩
  let : IsTopologicalGroup G := isTopologicalGroup_of_discreteTopology
  obtain ⟨f, hf⟩ := hUniv G (unitDiscreteMetric_left G) (weightBound_discrete_of_card hG)
  exact ⟨f, hf.injective⟩

end InvariantsUniversality.OmittedGroup

#print axioms InvariantsUniversality.OmittedGroup.existsUniversalAbstract_of_power
