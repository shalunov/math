module

public import ParentTarget
public import CountVariance
@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace FiniteOrderHelper.QuantumJoin
open FreeQuantum JumpVariance
/-- Sole glue hypothesis: the variational increment above the actual free-spin
value tends on this scale to the proved flip variance contribution. This
hypothesis, not the closed numerical coefficients, is the remaining work. -/
theorem add_variational_increment {β Γ : ℝ} (hβ : 0 < β) (hΓ : 0 < Γ)
    (Φ : ℕ → ℝ)
    (hinc : Tendsto (fun p : ℕ => (p:ℝ)^2 *
        (Φ p - Paper3.free β Γ - β/2*I β Γ p)) atTop
        (𝓝 (variance J (μ β Γ) / (32*Paper3.kappa β Γ^4)))) :
    Tendsto (fun p : ℕ => (p:ℝ)^2 *
       (Φ p - Paper3.free β Γ - Paper3.quantum1 β Γ / p)) atTop
       (𝓝 (Paper3.quantum2 β Γ)) := by
  have h := hinc.add (free_part_of_parent_target β Γ hβ hΓ)
  rw [actual_jump_variance hβ.le hΓ.le] at h
  convert h using 1
  · ext p; ring
  · congr 1; ring
end FiniteOrderHelper.QuantumJoin
#print axioms FiniteOrderHelper.QuantumJoin.add_variational_increment
