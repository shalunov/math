module
public import WeightedPencilMixed16
public import WeightedPencilArea16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16.AffineSlice
theorem shear_volume (c:ℂ){T:Set Plane}(tm:MeasurableSet T):volume (shear c ⁻¹' T)=volume T:=by
  rw [Measure.volume_eq_prod,Measure.prod_apply_symm ((shear c).continuous.measurable tm),Measure.prod_apply_symm tm]
  apply lintegral_congr;intro y
  let E:= (fun x:ℂ=>(x,y)) ⁻¹' T
  change volume ((fun x:ℂ=>x+(-(c*y))) ⁻¹' E)=volume E
  exact measure_preimage_add_right _ _ _
@[simp] theorem shear_jacobian (c:ℂ):frameJac (shear c)=1:=by
  let e:=shear c
  letI : (volume:Measure Plane).IsAddHaarMeasure:=by rw [Measure.volume_eq_prod];infer_instance
  let T:=ball (0:Plane) 1
  have b:= (volume:Measure Plane).addHaar_preimage_continuousLinearEquiv (e.restrictScalars ℝ) T
  change volume (shear c ⁻¹' T) = ENNReal.ofReal (frameJac e)*volume T at b
  rw [shear_volume c measurableSet_ball] at b
  have nf:volume T≠⊤:=measure_ball_lt_top.ne
  have nz:volume T≠0:=(measure_ball_pos volume _ zero_lt_one).ne'
  have bb:1=ENNReal.ofReal (frameJac e):= (ENNReal.mul_left_inj nz nf).mp ((one_mul (volume T)).trans b)
  have val:=congrArg ENNReal.toReal bb.symm
  simpa only [ENNReal.toReal_ofReal (show 0≤frameJac e from abs_nonneg _),ENNReal.toReal_one] using val
end EAC.ResultI.Weighted15.Divisor16.AffineSlice
end
