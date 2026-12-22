module
public import WeightedShellMeasures15
public import WeightedShellCutoffs15
public import Mathlib.Analysis.Calculus.Deriv.Support
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff
namespace EAC.ResultI.Weighted15.Shell16
def phi(y:ℝ):ℝ:=Real.smoothTransition (2-y^2)
theorem smooth_phi:ContDiff ℝ ∞ phi:=Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))
theorem compact_phi:HasCompactSupport phi:=by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=(-2:ℝ)) (b:=2))
    intro x hx;by_contra bad
    have zz:2-x^2≤0:=by
      rcases lt_or_ge x (-2) with h|h
      · nlinarith [sq_nonneg (x+2)]
      · have hi:2<x:=lt_of_not_ge fun le=>bad ⟨h,le⟩
        nlinarith [sq_nonneg (x-2)]
    exact hx (Real.smoothTransition.zero_of_nonpos zz)
theorem phi_nonneg(y:ℝ):0≤phi y:=Real.smoothTransition.nonneg _
theorem phi_one(y:ℝ):phi y≤1:=Real.smoothTransition.le_one _
theorem phi_local {y:ℝ}(hy:|y|<1):phi =ᶠ[𝓝 y] (fun _=>1):=by
    filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const hy] with z hz
    exact Real.smoothTransition.one_of_one_le (by have h:=abs_lt.mp hz;nlinarith [mul_nonneg (by linarith : 0≤1-z) (by linarith : 0≤1+z)])

def eps(k:ℕ):ℝ:=1/((k:ℝ)+1)
theorem eps_pos(k:ℕ):0<eps k:=by dsimp [eps];positivity
theorem eps_le(k:ℕ):eps k≤1:=by apply (div_le_one (by positivity:0<(k:ℝ)+1)).mpr;linarith [Nat.cast_nonneg (α:=ℝ) k]
def truncated(g:ℝ→ℝ)(k:ℕ)(y:ℝ):ℝ:=phi (eps k*y)*g y
theorem trunc_smooth {g:ℝ→ℝ}(sm:ContDiff ℝ ∞ g)(k:ℕ):ContDiff ℝ ∞ (truncated g k):=
  (smooth_phi.comp (contDiff_const.mul contDiff_id)).mul sm
theorem trunc_compact (g:ℝ→ℝ)(k:ℕ):HasCompactSupport (truncated g k):=by
  have h:HasCompactSupport (fun y:ℝ=>phi (eps k*y)):=compact_phi.comp_smul (G₀:=ℝ) (eps_pos k).ne'
  exact h.mul_right (f':=g)
theorem trunc_agrees (g:ℝ→ℝ)(y:ℝ):∀ᶠ k in atTop,truncated g k =ᶠ[𝓝 y]g:=by
  have lim:Tendsto (fun k=>eps k*y) atTop (𝓝 0):=by simpa [eps] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).mul_const y
  filter_upwards [lim.eventually (ball_mem_nhds _ (zero_lt_one : (0:ℝ)<1))] with k hk
  have ee:=phi_local (y:=eps k*y) (by simpa [Metric.mem_ball,Real.dist_eq] using hk)
  have ee':(fun z:ℝ=>phi (eps k*z)) =ᶠ[𝓝 y] (fun _=>1):=ee.comp_tendsto (continuous_const.mul continuous_id).continuousAt
  filter_upwards [ee'] with z hz;change phi (eps k*z)*g z=g z;rw [hz,one_mul]
end EAC.ResultI.Weighted15.Shell16
end
