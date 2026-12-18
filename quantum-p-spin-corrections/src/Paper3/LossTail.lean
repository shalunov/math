module

public import Paper3.GridCells
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace Paper3.Lap
open Cut Thermo
attribute [local instance] PiCountable.metricSpace
variable {n p : ℕ} {β Γ : ℝ}
open Interp
variable {μ ν : Measure Loop} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {h f : Loop → ℝ} {δ ε r : ℝ}

theorem penalty_small (μ : Measure Loop) [IsProbabilityMeasure μ] (L K : ℝ) :
    ∃ k, (∫ x, Real.exp (penalty L K k x) ∂μ) ≤ 1 := by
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
  have ht := tendsto_integral_of_dominated_convergence (μ:=μ)
    (F:=fun k w => Real.exp (penalty L K k w)) (f:=fun _ => Real.exp (-1)) (fun _ => C)
    (fun k => (penalty_B L K k).es.meas.aestronglyMeasurable) (integrable_const _)
    (fun k => ae_of_all _ (hb k)) (ae_of_all _ hl)
  rw [integral_const,smul_eq_mul,probReal_univ,one_mul] at ht
  exact (ht.eventually_le_const (Real.exp_lt_one_iff.mpr (by norm_num))).exists

theorem loss_cost (μ : Measure Loop) [IsProbabilityMeasure μ] (p : ℕ) (hβ : 0 ≤ β)
    (b : ℝ) (hd : 0 < δ) :
    ∃ k, ∀ n : ℕ, integralZ μ p β {w : Paths n | n*δ ≤ total (Thermo.loss β k) w}
      ≤ Real.exp (n*b) := by
  let K := (β^2/4+|b|+1)/δ
  have hk : 0 ≤ K := by unfold K; positivity
  obtain ⟨k,he⟩ := penalty_small μ β K
  refine ⟨k,?_⟩
  intro n
  let A := Real.exp (n*b)
  have hi := (((total_B (penalty_B β K k) n).es).int (law μ n)).const_mul A
  have hm := measurableSet_le (measurable_const (a:=(n:ℝ)*δ))
    (total_B (site_B β (err_joint k)) n).meas
  refine (setIntegral_mono_on ((weight_B n p hβ).int (law μ n)).integrableOn
    hi.integrableOn hm ?_).trans ((setIntegral_le_integral hi (ae_of_all _ fun _ =>
      mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)).trans ?_)
  · intro w hw
    change n*δ ≤ total (Thermo.loss β k) w at hw
    have ht := mul_le_mul_of_nonneg_left hw hk
    unfold K at ht
    rw [mul_left_comm,div_mul_cancel₀ _ hd.ne'] at ht
    have he' : total (penalty β K k) w = K*total (Thermo.loss β k) w-n := by
      simp [total,penalty,sum_sub_distrib,mul_sum]
    change weight p β w ≤ A*Real.exp (total (penalty β K k) w)
    rw [weight,he']
    unfold A K
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith [(cov_bounds p hβ w).2,
      mul_le_mul_of_nonneg_left (neg_abs_le b) (Nat.cast_nonneg n)]
  change (∫ w, A * Real.exp (total (penalty β K k) w) ∂law μ n) ≤ A
  rw [integral_const_mul,product_exp]
  exact mul_le_of_le_one_right (Real.exp_pos _).le
    (pow_le_one₀ (integral_nonneg fun _ => (Real.exp_pos _).le) he)
end Paper3.Lap
