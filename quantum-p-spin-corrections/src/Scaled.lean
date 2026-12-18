module

public import Physical
@[expose] public section

open Filter
open scoped Topology
namespace FiniteOrderHelper.FreeQuantum
/-- The free-spin contribution in the exact second-coefficient convergence
format used in Paper3.Target, without the separate variational correction. -/
theorem free_loop_scaled_tendsto (β Γ : ℝ) (hβ : 0<β) (hΓ : 0<Γ) :
  Tendsto (fun p : ℕ => (p:ℝ)^2 *
    (β/2 * I β Γ p - (β/(4*κ β Γ))/p)) atTop
    (𝓝 (β*(Γ^2-κ β Γ^2)/(4*κ β Γ^3))) := by
  obtain ⟨M,hM⟩ := free_loop_two_coefficients β Γ hβ hΓ
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hsmall := (tendsto_const_div_atTop_nhds_zero_nat (𝕜:=ℝ) M).eventually_lt_const hε
  filter_upwards [hM, hsmall, eventually_ge_atTop 1] with p hp hs h1
  have hpp : 0<(p:ℝ) := by exact_mod_cast (by omega : 0 < p)
  rw [Real.dist_eq]
  refine lt_of_le_of_lt ?_ hs
  apply (le_div_iff₀ hpp).mpr
  calc
    _ = |(p:ℝ)^3*((β/2)*I β Γ p - β/(4*κ β Γ*p) -
         β*(Γ^2-κ β Γ^2)/(4*κ β Γ^3*(p:ℝ)^2))| := by
      conv_lhs => rhs; rw [← abs_of_pos hpp]
      rw [← abs_mul]
      congr 1
      have hk : 0 < κ β Γ := by
        unfold κ
        rw [Real.tanh_eq_sinh_div_cosh]
        exact mul_pos hΓ (div_pos (Real.sinh_pos_iff.mpr (mul_pos hβ hΓ)) (Real.cosh_pos _))
      field_simp [hk.ne',hpp.ne'] <;> ring
    _ ≤ M := hp
end FiniteOrderHelper.FreeQuantum
#print axioms FiniteOrderHelper.FreeQuantum.free_loop_scaled_tendsto
