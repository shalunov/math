module
public import StrictCorrectionSyntax15
@[expose] public section
noncomputable section
open Set Filter Topology Metric Asymptotics
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count Count.HP Count.HP.Geo Count.HP.Uniform Count.HP.Uniform.SurfaceCount StrictCone StrictCone.Freeze15
variable {n d k:ℕ} {α:Type} {U:Set (α→ℂ)}
def width (M:ℕ) (C R:ℝ):ℝ:=C*(1/R+Real.log R/R^M)
theorem width_zero (M:ℕ) (pos:0<M) (C:ℝ):Tendsto (width M C) atTop (𝓝 0):=by
  have small:Tendsto (fun R:ℝ=>Real.log R/R^M) atTop (𝓝 0):=by
    simpa only [Real.rpow_natCast] using (isLittleO_log_rpow_atTop (Nat.cast_pos.mpr pos : 0 < (M:ℝ))).tendsto_div_nhds_zero
  change Tendsto (fun R:ℝ=>C*(1/R+Real.log R/R^M)) atTop (𝓝 0)
  simpa only [one_div,zero_add,mul_zero] using (tendsto_inv_atTop_zero.add small).const_mul C

def pathArg (M:ℕ) (C:ℝ) (b:Space d) (R:ℝ) (v:Space d):Vec (d+1):=
  plotPoint b R (fun i=>width M C R*v i)
theorem path_form (M:ℕ) (C:ℝ) (b:Space d) {R:α→ℝ} {v:α→Space d} (hr:T true U R) (hv:V true U v):
    ∀i,Expr true U (fun a=>pathArg M C b (R a) (v a) i):=by
  apply plot_form b hr
  intro i;exact ttimes (ttimes (c C) (tplus (Uniform.div (c 1) hr) (Uniform.div (tlog hr) (tpower hr M)))) (hv i)
theorem all_args_near (M:ℕ) (mp:0<M) (C:ℝ) (b:Space d) {P:Vec (d+1)→Prop}
    (p:∀ᶠ z in 𝓝 (Freeze15.center b),P z):∀ᶠ R:ℝ in atTop,∀v,inBox v→P (pathArg M C b R v):=by
  obtain ⟨e,ep,valid⟩:=Metric.mem_nhds_iff.mp p
  have ts:Tendsto (fun R:ℝ=>R⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  filter_upwards [ts.eventually (Metric.ball_mem_nhds _ ep),(width_zero M mp C).eventually (Metric.ball_mem_nhds _ ep)] with R rt wt v vb
  apply valid;apply (dist_pi_lt_iff ep).mpr;intro i
  cases i using Fin.cases with
  | zero=>
    change dist (1/(R:ℂ)) (boundaryInclusion d (imagCenter b) 0)<e
    simpa only [boundaryInclusion_head,dist_zero_right,one_div,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_inv] using
      (show |R⁻¹|<e by simpa only [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] using rt)
  | succ i=>
    simp only [pathArg,plotPoint,Fin.cons_succ,Freeze15.center,boundaryInclusion_tail,imagCenter,imagScalar,dist_eq_norm,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_mul]
    have w:|width M C R|<e:=by simpa only [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] using wt
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) (vb i)) w
theorem coded_args (M:ℕ) (mp:0<M) (C:ℝ) (b:Space d) {f:Vec (d+1)→Vec n} (fc:CodedPuncturedAt f (Freeze15.center b)):
    ∃S:Set (Vec (d+1)×Vec n),ComplexCode S ∧∀ᶠ R:ℝ in atTop,∀v,inBox v→∀y,
      (pathArg M C b R v,y)∈S ↔ y=f (pathArg M C b R v):=by
  obtain ⟨S,cs,h⟩:=fc
  refine ⟨S,cs,?_⟩
  filter_upwards [all_args_near M mp C b h,eventually_gt_atTop (0:ℝ)] with R hr pos v vb
  apply hr v vb
  change (1:ℂ)/(R:ℂ)≠0
  exact div_ne_zero one_ne_zero (Complex.ofReal_ne_zero.mpr pos.ne')
end EAC.ResultI.Phase15
end
