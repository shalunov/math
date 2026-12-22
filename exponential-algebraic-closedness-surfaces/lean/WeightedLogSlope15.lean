module
public import WeightedRowMultiplier15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ContDiff Interval
namespace EAC.ResultI.Weighted15

theorem absBase_nonneg (x:ℝ):0≤absBase x:=by
  rcases le_total 0 x with h|h
  · exact intervalIntegral.integral_nonneg h (fun t ht=>wallSlope_zero ▸ wallSlope_mono ht.1)
  · unfold absBase;rw [intervalIntegral.integral_symm,←intervalIntegral.integral_neg]
    exact intervalIntegral.integral_nonneg h (fun t ht=>neg_nonneg.mpr (wallSlope_zero ▸ wallSlope_mono ht.2))

theorem absApprox_nonneg {q:ℝ} (qp:0<q) (x:ℝ):0≤absApprox q x:=mul_nonneg qp.le (absBase_nonneg _)

def logSlope (q δ x:ℝ):ℝ:=wallSlope (x/q)/(absApprox q x+δ)
theorem logSlope_smooth {q δ:ℝ} (qp:0<q) (dp:0<δ):ContDiff ℝ ∞ (logSlope q δ):=
  (wallSlope_smooth.comp (contDiff_id.div_const _)).div ((absApprox_smooth _).add contDiff_const)
    (fun x=>(add_pos_of_nonneg_of_pos (absApprox_nonneg qp x) dp).ne')
theorem logSlope_deriv {q δ:ℝ} (qp:0<q) (dp:0<δ) (x:ℝ):
    deriv (logSlope q δ) x=2*thinKernel absKernel q x/(absApprox q x+δ)-(logSlope q δ x)^2:=by
  have p:0<absApprox q x+δ:=add_pos_of_nonneg_of_pos (absApprox_nonneg qp x) dp
  rw [show deriv (logSlope q δ) x=_ from ((absApprox_hess qp x).div ((absApprox_grad qp x).add_const δ) p.ne').deriv]
  unfold thinKernel logSlope;field_simp <;>ring

theorem logSlope_sq_limit (q δ:ℕ→ℝ) (qp:∀m,0<q m) (dp:∀m,0<δ m)
    (ql:Tendsto q atTop (𝓝 0)) (dl:Tendsto δ atTop (𝓝 0)) (x:ℝ):
    Tendsto (fun m=>(logSlope (q m) (δ m) x)^2) atTop (𝓝 (1/x^2)):=by
  by_cases z:x=0
  · subst x;simp [logSlope]
  have ap:Tendsto (fun m=>absApprox (q m) x) atTop (𝓝 |x|):=by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le (g:=fun _:ℕ=>(0:ℝ)) tendsto_const_nhds (by simpa using ql.const_mul 2) (fun _=>norm_nonneg _) (fun m=>absApprox_error (qp m) x)
  have dn:Tendsto (fun m=>(absApprox (q m) x+δ m)^2) atTop (𝓝 (|x|^2)):=by simpa only [add_zero] using (ap.add dl).pow 2
  have sn:Tendsto (fun m=>(wallSlope (x/q m))^2) atTop (𝓝 (1:ℝ)):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [ql.eventually (gt_mem_nhds (abs_pos.mpr z))] with m hm
    rcases lt_or_gt_of_ne z with xn|xp
    · rw [abs_of_neg xn] at hm;rw [wallSlope_lo (by rw [div_le_iff₀ (qp m)];linarith)];norm_num
    · rw [abs_of_pos xp] at hm;rw [wallSlope_hi (by rw [le_div_iff₀ (qp m)];linarith)];simp
  simpa only [logSlope,div_pow,sq_abs,Pi.div_def] using sn.div dn (pow_ne_zero _ (abs_ne_zero.mpr z))
end EAC.ResultI.Weighted15
end
