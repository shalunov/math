module

public import Paper3.GridTime
@[expose] public section

noncomputable section
open MeasureTheory Filter Topology Finset
namespace Paper3.Thermo
open Interp
variable {n p : ℕ} {L Γ : ℝ}
def penalty (L K : ℝ) (k : ℕ) (w : Loop) := K * loss L k w - 1
theorem penalty_B (L K : ℝ) (k : ℕ) : B (penalty L K k) :=
  ((site_B L (err_joint k)).cm K).sub (B.const _)

theorem penalty_limit (hL : 0 ≤ L) (hΓ : 0 ≤ Γ) (K : ℝ) :
    Tendsto (fun k => Interp.Z (bare L Γ) (penalty L K k)) atTop
      (𝓝 (Real.cosh (L*Γ) * Real.exp (-1))) := by
  have := bare_fin hL hΓ
  let C := Real.exp (|K| * (2*(area L).real Set.univ)-1)
  have hb (k : ℕ) (w : Loop) : ‖Real.exp (penalty L K k w)‖ ≤ C := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    refine sub_le_sub ?_ le_rfl
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (loss_bd L k w) (abs_nonneg K))
  have hl (w : Loop) : Tendsto (fun k => Real.exp (penalty L K k w)) atTop (𝓝 (Real.exp (-1))) := by
    simpa only [penalty,mul_zero,zero_sub] using
      (((loss_zero L w).const_mul K).sub_const 1).rexp
  have ht := tendsto_integral_of_dominated_convergence (μ:=bare L Γ)
    (F:=fun k w => Real.exp (penalty L K k w)) (f:=fun _ => Real.exp (-1)) (fun _ => C)
    (fun k => (penalty_B L K k).es.meas.aestronglyMeasurable) (integrable_const _)
    (fun k => ae_of_all _ (hb k)) (ae_of_all _ hl)
  rw [integral_const,smul_eq_mul,bare_real hL hΓ] at ht
  exact ht

theorem exceptional (p : ℕ) (hL : 0 ≤ L) (hΓ : 0 ≤ Γ) {δ : ℝ} (hd : 0 < δ) :
    ∃ (k : ℕ) (a : Loop → ℝ), Safe p L Γ a ∧
      ∀ (n : ℕ) (w : Paths n), n*δ ≤ total (loss L k) w →
        actionCov p L w w / 2 ≤ total a w := by
  let K := (L^2/4+1)/δ
  have hk : 0 ≤ K := by unfold K; positivity
  have hh : Real.cosh (L*Γ) * Real.exp (-1) < Real.cosh (L*Γ) :=
    mul_lt_of_lt_one_right (Real.cosh_pos _) (Real.exp_lt_one_iff.mpr (by norm_num))
  obtain ⟨k,hk'⟩ := ((penalty_limit hL hΓ K).eventually_lt_const hh).exists
  refine ⟨k,penalty L K k,cheap_safe p hL hΓ (penalty_B _ _ _) hk'.le,?_⟩
  intro n w hw
  have he : total (penalty L K k) w = K * total (loss L k) w - n := by
    simp [total,penalty,sum_sub_distrib,mul_sum]
  rw [he]
  have h := mul_le_mul_of_nonneg_left hw hk
  unfold K at h
  rw [mul_left_comm,div_mul_cancel₀ _ hd.ne'] at h
  linarith [(cov_bounds p hL w).2]
end Paper3.Thermo
