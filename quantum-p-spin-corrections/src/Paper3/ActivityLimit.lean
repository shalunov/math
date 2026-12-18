module

public import Paper3.ActivityLaw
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
def calm (μ : Measure Loop) (p : ℕ) (β r : ℝ) (n : ℕ) :=
  integralZ μ p β (mobile n r)ᶜ

theorem activity_lower (a : Density μ h) (ha : (∫ x, moving x ∂changeLaw μ h) < r)
    (p : ℕ) (hβ : 0 ≤ β) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    Real.exp (n*(energyP p β (changeLaw μ h)-entropy μ h-2*ε)) ≤ calm μ p β r n := by
  have := a.prob
  exact lower_sets a (fun n => (mobile_meas n r).compl)
    (fun _ ht => activity_typical ha ht) p hβ hε

theorem activity_pos (hm : 0 < μ.real {atom true}) (p : ℕ) (hβ : 0 ≤ β)
    (hr : 0 < r) : ∀ᶠ n in atTop, 0 < calm μ p β r n := by
  obtain ⟨_,_,a,ha,_⟩ := activity_base hm p β hr
  exact (activity_lower a ha p hβ zero_lt_one).mono fun _ h => (Real.exp_pos _).trans_le h

theorem activity_upper (μ : Measure Loop) [IsProbabilityMeasure μ] (p : ℕ) (hβ : 0 ≤ β)
    (hr : 0 < r) (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    calm μ p β r n ≤ C*Real.exp (n*(sSup (activityScores μ p β r)+ε)) := by
  obtain ⟨C,hc,hh⟩ := upper_sets μ p hβ (sSup (activityScores μ p β r)) hε
  refine ⟨C,hc,?_⟩
  intro n hn
  apply hh n hn _ (mobile_meas n r).compl
  intro S hs g a
  exact le_csSup (activity_bound _ _ _ _) ⟨g,a.den,a.activity hr hs,rfl⟩

theorem activity_limit (hm : 0 < μ.real {atom true}) (p : ℕ) (hβ : 0 ≤ β)
    (hr : 0 < r) : Tendsto (fun n => Real.log (calm μ p β r n)/n)
      atTop (𝓝 (sSup (activityScores μ p β r))) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨v,⟨h,a,ha,rfl⟩,hv⟩ := exists_lt_of_lt_csSup (activity_base hm p β hr) hb
    filter_upwards [activity_lower a ha p hβ (div_pos (sub_pos.mpr hv) (by norm_num : (0:ℝ)<4)),
      eventually_gt_atTop 0] with n hn hn'
    have hh := Real.log_le_log (Real.exp_pos _) hn
    rw [Real.log_exp] at hh
    rw [lt_div_iff₀ (by positivity : (0:ℝ)<n)]
    linarith [mul_lt_mul_of_pos_left hv (by positivity : (0:ℝ)<n)]
  intro b hb
  obtain ⟨C,hc,hu⟩ := activity_upper μ p hβ hr (half_pos (sub_pos.mpr hb))
  have ht : Tendsto (fun n : ℕ => Real.log C/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [activity_pos hm p hβ hr,ht.eventually_lt_const (half_pos (sub_pos.mpr hb)),
    eventually_gt_atTop 0] with n hn he hn'
  have hh := Real.log_le_log hn (hu n hn')
  rw [Real.log_mul hc.ne' (Real.exp_pos _).ne',Real.log_exp] at hh
  have hp : (0:ℝ) < n := by positivity
  rw [div_lt_iff₀ hp] at he ⊢
  linarith
end Paper3.Lap

