module
public import WeightedTrueTimeMeasure15
public import WeightedRadialRamp15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ContDiff
namespace EAC.ResultI.Weighted15

def logMask (L x:ℝ):ℝ:=if x=0 then 0 else Real.smoothTransition ((Real.log x+2*L)/L)
theorem logMask_zero_near {L:ℝ} (lp:0<L):logMask L=ᶠ[𝓝 0]fun _=>0:=by
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) (Real.exp_pos (-2*L))] with x hx
  by_cases h:x=0
  · simp [logMask,h]
  · rw [logMask,if_neg h];apply Real.smoothTransition.zero_of_nonpos;apply div_nonpos_of_nonpos_of_nonneg _ lp.le
    have m:|x|<Real.exp (-2*L):=by simpa [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] using hx
    have l:Real.log |x|< -2*L:=(Real.log_lt_iff_lt_exp (abs_pos.mpr h)).mpr m
    rw [Real.log_abs] at l;linarith
theorem logMask_away {L x:ℝ} (h:x≠0):logMask L=ᶠ[𝓝 x]fun y=>Real.smoothTransition ((Real.log y+2*L)/L):=
  (eventually_ne_nhds h).mono (fun _ hv=>if_neg hv)
theorem logMask_smooth {L:ℝ} (lp:0<L):ContDiff ℝ ∞ (logMask L):=by
  apply contDiff_iff_contDiffAt.mpr;intro x;by_cases h:x=0
  · subst x;exact contDiffAt_const.congr_of_eventuallyEq (logMask_zero_near lp)
  · exact (Real.smoothTransition.contDiffAt.comp x (((Real.contDiffAt_log.mpr h).add contDiffAt_const).div_const _)).congr_of_eventuallyEq (logMask_away h)
theorem logMask_range (L x:ℝ):0≤logMask L x ∧ logMask L x≤1:=by
  unfold logMask;split_ifs
  · norm_num
  · exact ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
theorem logMask_deriv {L x:ℝ} (h:x≠0):
    deriv (logMask L) x=deriv Real.smoothTransition ((Real.log x+2*L)/L)*(x⁻¹/L):=by
  rw [(logMask_away h).deriv_eq]
  exact (((@Real.smoothTransition.contDiff 1).differentiable (by simp) _).hasDerivAt.comp x (((Real.hasDerivAt_log h).add_const (2*L)).div_const L)).deriv
theorem logMask_gradient:
    ∃C:ℝ,0<C ∧ ∀L:ℝ,0<L→∀x:ℝ,|deriv (logMask L) x|≤(C/L)/|x|:=by
  obtain ⟨C,cp,b⟩:=transition_slope_bound
  refine ⟨C,cp,?_⟩;intro L lp x;by_cases h:x=0
  · subst x;rw [(logMask_zero_near lp).deriv_eq];simp
  · rw [logMask_deriv h,abs_mul,abs_div,abs_inv,abs_of_pos lp,abs_of_nonneg (b _).1]
    calc _≤C*(|x|⁻¹/L):=mul_le_mul_of_nonneg_right (b _).2 (by positivity)
         _=_:=by ring
theorem logMask_limit (x:ℝ):Tendsto (fun j:ℕ=>logMask ((j:ℝ)+1) x) atTop (𝓝 (if x=0 then 0 else 1)):=by
  by_cases h:x=0
  · simp [logMask,h]
  rw [if_neg h];apply tendsto_const_nhds.congr'
  obtain ⟨j,hj⟩:=exists_nat_ge (-Real.log x)
  filter_upwards [eventually_ge_atTop j] with m hm
  have le:(j:ℝ)≤m:=by exact_mod_cast hm
  rw [logMask,if_neg h,Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by positivity)).mpr (by linarith))]
end EAC.ResultI.Weighted15
end
