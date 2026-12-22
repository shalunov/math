module
public import WeightedRowMultiplier15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ContDiff
namespace EAC.ResultI.Weighted15
variable {n:ℕ}
theorem row_restrict_of_gradient (μ:Measure (Vec (n+1))) (J:Fin (n+1)→Vec (n+1)→ℂ) (li:∀i,LocallyIntegrable (J i) μ) (cl:RowClosed μ J)
    (cross:LocallyIntegrable (fun x=>‖J 0 x‖/|timeIm x|) μ):
    RowClosed (μ.restrict {x|timeIm x≠0}) J:=by
  intro f fs fc
  have tmeas:Measurable (timeIm (n:=n)):=timeIm.continuous.measurable
  have ai i:Integrable (fun x=>dz i f x*J i x) μ:=(li i).integrable_smul_left_of_hasCompactSupport (dz_smooth i fs).continuous (compact_dz i _ fc)
  have bi:Integrable (fun x=>f x*J 0 x) μ:=(li 0).integrable_smul_left_of_hasCompactSupport fs.continuous fc
  have cn:HasCompactSupport (fun x=>‖f x‖):=fc.comp_left (norm_zero:‖(0:ℂ)‖=0)
  have w:=cross.integrable_smul_left_of_hasCompactSupport fs.continuous.norm cn
  have wi:Integrable (fun x=>‖f x*J 0 x‖/|timeIm x|) μ:=by
    simpa only [norm_mul,smul_eq_mul,mul_div_assoc] using w
  have da:=tendsto_finsetSum Finset.univ (fun i _=>mask_integral_limit μ timeIm tmeas _ (ai i))
  have db:=(mask_slope_integral_limit μ timeIm tmeas _ bi.aestronglyMeasurable wi).const_mul (-Complex.I/2)
  have d:=da.add db
  have z:=tendsto_nhds_unique d (tendsto_const_nhds.congr fun m=>(row_multiplier μ J li cl f fs fc _ (logMask_smooth (by positivity : (0:ℝ)<(m:ℝ)+1))).symm)
  simpa only [mul_zero,add_zero] using z
end EAC.ResultI.Weighted15
end
