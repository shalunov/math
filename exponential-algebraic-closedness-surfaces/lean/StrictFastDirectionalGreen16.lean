module
public import StrictFirstComplexCurrent16
public import WeightedPencilMixed16
public import WeightedIntegratedGain16
public import ECCountPrintedNewtonHeight16
@[expose] public section
noncomputable section
set_option maxHeartbeats 700000
open Set Filter Topology Metric Function MeasureTheory Real Complex
open scoped Classical ENNReal ComplexConjugate ContDiff
namespace EAC.ResultI.Weighted15.Divisor16.AffineSlice
open Fan
private theorem first_parts (f g:Plane→ℝ)(u:Plane)(fs:ContDiff ℝ ∞ f)(gs:ContDiff ℝ ∞ g)(fc:HasCompactSupport f):
    ∫x,f x*fderiv ℝ g x u= -∫x,fderiv ℝ f x u*g x:=by
  letI:(volume:Measure Plane).IsAddHaarMeasure:=by rw [Measure.volume_eq_prod];infer_instance
  have dc {h:Plane→ℝ}(p:ContDiff ℝ ∞ h):Continuous fun x=>fderiv ℝ h x u:=(p.continuous_fderiv (by simp)).clm_apply continuous_const
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact ((dc fs).mul gs.continuous).integrable_of_hasCompactSupport (fc.fderiv_apply (𝕜:=ℝ) u).mul_right
  · exact (fs.continuous.mul (dc gs)).integrable_of_hasCompactSupport fc.mul_right
  · exact (fs.continuous.mul gs.continuous).integrable_of_hasCompactSupport fc.mul_right
  · exact fun x _=>fs.differentiable (by simp) x
  · exact fun x _=>gs.differentiable (by simp) x
def drift2 (f:Plane→ℝ)(u:Plane)(x:Plane):ℝ:=fderiv ℝ (fun q=>fderiv ℝ f q u) x u
theorem drift_smooth {f:Plane→ℝ}(fs:ContDiff ℝ ∞ f)(u:Plane):ContDiff ℝ ∞ (fun q=>fderiv ℝ f q u):=by
  exact (fs.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
theorem twice_parts (f g:Plane→ℝ)(u:Plane)(fs:ContDiff ℝ ∞ f)(gs:ContDiff ℝ ∞ g)(fc:HasCompactSupport f):
    ∫x,f x*drift2 g u x=∫x,drift2 f u x*g x:=by
  have p:=first_parts f (fun q=>fderiv ℝ g q u) u fs (drift_smooth gs u) fc
  have q:=first_parts (fun q=>fderiv ℝ f q u) g u (drift_smooth fs u) gs (fc.fderiv_apply ℝ u)
  change _= -∫x,fderiv ℝ f x u*fderiv ℝ g x u at p
  exact p.trans (congrArg Neg.neg q |>.trans (neg_neg _))
theorem curve_parts (f g:Plane→ℝ)(u:Plane)(fs:ContDiff ℝ ∞ f)(gs:ContDiff ℝ ∞ g)(fc:HasCompactSupport f):
    ∫x,f x*curveLevi g x u=∫x,curveLevi f x u*g x:=by
  have eq(h:Plane→ℝ)(s:ContDiff ℝ ∞ h)(x:Plane):curveLevi h x u=drift2 h u x+drift2 h (I•u) x:=by
    have ss:ContDiffAt ℝ 2 h x:=s.contDiffAt.of_le (by simp)
    unfold curveLevi;rw [←planeSecond ss,←planeSecond ss];rfl
  have di(h:Plane→ℝ)(s:ContDiff ℝ ∞ h)(v:Plane):Continuous (drift2 h v):=(drift_smooth (drift_smooth s v) v).continuous
  have cap(v:Plane):HasCompactSupport (drift2 f v):=(fc.fderiv_apply (𝕜:=ℝ) v).fderiv_apply ℝ v
  simp only [eq g gs,eq f fs,mul_add,add_mul]
  have mi(v:Plane):Integrable (fun x=>f x*drift2 g v x) volume:=(fs.continuous.mul (di g gs v)).integrable_of_hasCompactSupport fc.mul_right
  have ni(v:Plane):Integrable (fun x=>drift2 f v x*g x) volume:=((di f fs v).mul gs.continuous).integrable_of_hasCompactSupport (cap v).mul_right
  rw [integral_add (mi u) (mi (I•u)),integral_add (ni u) (ni (I•u)),
    twice_parts f g u fs gs fc,twice_parts f g (I•u) fs gs fc]
end EAC.ResultI.Weighted15.Divisor16.AffineSlice
end

