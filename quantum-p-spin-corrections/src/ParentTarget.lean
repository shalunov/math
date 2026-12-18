module

public import Scaled
public import Paper3.Target
@[expose] public section

open Filter
open scoped Topology
namespace FiniteOrderHelper.FreeQuantum
/-- Exact glue to the old checkpoint's normalization; the variational jump-count
term is subtracted, because it is a separate obligation, not our free integral. -/
theorem free_part_of_parent_target (β Γ : ℝ) (hβ : 0<β) (hΓ : 0<Γ) :
  Tendsto (fun p : ℕ => (p:ℝ)^2 *
    (β/2 * I β Γ p - Paper3.quantum1 β Γ / p)) atTop
    (𝓝 (Paper3.quantum2 β Γ - ((β*Γ)*Real.tanh (β*Γ) +
      (β*Γ)^2 / Real.cosh (β*Γ)^2) / (32*(Paper3.kappa β Γ)^4))) := by
  simpa only [Paper3.quantum1, Paper3.quantum2, add_sub_cancel_right,
    Paper3.kappa, κ] using free_loop_scaled_tendsto β Γ hβ hΓ
end FiniteOrderHelper.FreeQuantum
#print axioms FiniteOrderHelper.FreeQuantum.free_part_of_parent_target
