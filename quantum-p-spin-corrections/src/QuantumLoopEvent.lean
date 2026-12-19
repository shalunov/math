module

public import QuantumEvent
public import CountMGF
public import Paper3.Occupation

@[expose] public section

open MeasureTheory Set InformationTheory
open scoped ENNReal
namespace FiniteOrderHelper.QuantumLocal

def disagree (s t : ℝ) : Set Paper3.Loop := {w | Paper3.value w s ≠ Paper3.value w t}

theorem disagree_measurable (s t : ℝ) : MeasurableSet (disagree s t) := by
  have hm (u : ℝ) : Measurable (fun w : Paper3.Loop => Paper3.value w u) :=
    Paper3.measurable_value.comp (f := fun w : Paper3.Loop => (w, u))
      (measurable_id.prodMk measurable_const)
  exact (measurableSet_eq_fun (hm s) (hm t)).compl

/-- Actual normalized one-site loop law: the two-time mismatch event is a
measurable binary observation of the full law, and incurs no extra entropy. -/
theorem loop_disagree_KL {β Γ : ℝ} (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ)
    (ν : Measure Paper3.Loop) [IsProbabilityMeasure ν] (s t : ℝ)
    (hD : klDiv ν (JumpVariance.μ β Γ) ≠ ⊤)
    (hu : 0 < (JumpVariance.μ β Γ).real (disagree s t))
    (hu' : (JumpVariance.μ β Γ).real (disagree s t) < 1) :
    binaryKL (ν.real (disagree s t)) ((JumpVariance.μ β Γ).real (disagree s t)) ≤
      (klDiv ν (JumpVariance.μ β Γ)).toReal := by
  letI := JumpVariance.free_prob hβ hΓ
  obtain ⟨hAC,hInt⟩ := klDiv_ne_top_iff.mp hD
  exact event_binaryKL hAC hInt (disagree_measurable s t) hu hu'

end FiniteOrderHelper.QuantumLocal
#print axioms FiniteOrderHelper.QuantumLocal.loop_disagree_KL
