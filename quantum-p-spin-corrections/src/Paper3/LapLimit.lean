module

public import Paper3.LapLower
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

theorem region_pos (μ : Measure Loop) [IsProbabilityMeasure μ] (p : ℕ) (hβ : 0 ≤ β)
    (hr : 0 < r) : ∀ᶠ n in atTop, 0 < region μ p β r n := by
  obtain ⟨_,a,ha,_⟩ := baseline μ p β hr
  exact (lower a ha p hβ zero_lt_one).mono fun _ h => (Real.exp_pos _).trans_le h

theorem laplace_prob (μ : Measure Loop) [IsProbabilityMeasure μ] (p : ℕ) (hβ : 0 ≤ β)
    (hr : 0 < r) : Tendsto (fun n => Real.log (region μ p β r n)/n)
      atTop (𝓝 (best μ p β r)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨v,⟨h,a,ha,rfl⟩,hv⟩ := exists_lt_of_lt_csSup ⟨_,baseline μ p β hr⟩ hb
    filter_upwards [lower a ha p hβ (div_pos (sub_pos.mpr hv) (by norm_num : (0:ℝ)<4)),
      eventually_gt_atTop 0] with n hn hn'
    have hh := Real.log_le_log (Real.exp_pos _) hn
    rw [Real.log_exp] at hh
    rw [lt_div_iff₀ (by positivity : (0:ℝ)<n)]
    linarith [mul_lt_mul_of_pos_left hv (by positivity : (0:ℝ)<n)]
  intro b hb
  obtain ⟨C,hc,hu⟩ := upper μ p hβ r (half_pos (sub_pos.mpr hb))
  have ht : Tendsto (fun n : ℕ => Real.log C/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [region_pos μ p hβ hr,ht.eventually_lt_const (half_pos (sub_pos.mpr hb)),
    eventually_gt_atTop 0] with n hn he hn'
  have hh := Real.log_le_log hn (hu n hn')
  rw [Real.log_mul hc.ne' (Real.exp_pos _).ne',Real.log_exp] at hh
  have hp : (0:ℝ) < n := by positivity
  rw [div_lt_iff₀ hp] at he ⊢
  linarith
end Paper3.Lap
