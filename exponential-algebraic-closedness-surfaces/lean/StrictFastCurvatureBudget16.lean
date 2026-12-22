module
public import StrictFastDirectionalGreen16
@[expose] public section
noncomputable section
set_option maxHeartbeats 750000
open Set Filter Topology Metric Function MeasureTheory Real Complex
open scoped Classical ENNReal ComplexConjugate ContDiff
namespace EAC.ResultI.Weighted15.Divisor16.AffineSlice
open Fan
theorem levi_drift {f:Plane→ℝ}(fs:ContDiff ℝ ∞ f)(v x:Plane):curveLevi f x v=drift2 f v x+drift2 f (I•v) x:=by
  have s:ContDiffAt ℝ 2 f x:=fs.contDiffAt.of_le (by simp)
  unfold curveLevi;rw [←planeSecond s,←planeSecond s];rfl
theorem levi_smooth {f:Plane→ℝ}(fs:ContDiff ℝ ∞ f)(v:Plane):ContDiff ℝ ∞ (fun x=>curveLevi f x v):=by
  simp_rw [levi_drift fs];exact (drift_smooth (drift_smooth fs v) v).add (drift_smooth (drift_smooth fs (I•v)) (I•v))
theorem levi_off {f:Plane→ℝ}{x:Plane}(n:x∉tsupport f)(v:Plane):curveLevi f x v=0:=by
  have h:f=ᶠ[𝓝 x]0:=notMem_tsupport_iff_eventuallyEq.mp n
  rw [curveLevi,h.fderiv (𝕜:=ℝ) |>.fderiv_eq];simp
theorem levi_compact {f:Plane→ℝ}(fc:HasCompactSupport f)(v:Plane):HasCompactSupport (fun x=>curveLevi f x v):=by
  apply HasCompactSupport.intro' fc (isClosed_tsupport _);intro x hx;exact levi_off hx v
theorem local_curvature_budget (κ:Plane→ℝ)(ks:ContDiff ℝ ∞ κ)(kc:HasCompactSupport κ)
    (nn:∀x,0≤κ x)(u:Plane){K:Set Plane}(km:MeasurableSet K)(one:∀x∈K,1≤κ x)(M:ℝ)(mp:0≤M):
    ∃C≥0,∀h:Plane→ℝ,ContDiff ℝ ∞ h→(∀x∈tsupport κ,|h x|≤M)→(∀x∈tsupport κ,0≤curveLevi h x u)→
      (∫x in K,|curveLevi h x u|)≤C:=by
  let C:=M*(∫x,|curveLevi κ x u|);refine ⟨C,mul_nonneg mp (integral_nonneg fun x=>abs_nonneg _),?_⟩;intro h hs height pos
  have bound:Integrable (fun x=>κ x*curveLevi h x u) volume:=(ks.continuous.mul (levi_smooth hs u).continuous).integrable_of_hasCompactSupport kc.mul_right
  have integralK:Integrable (fun x=>|curveLevi κ x u|) volume:=(levi_smooth ks u).continuous.abs.integrable_of_hasCompactSupport (levi_compact kc u).abs
  have inside(x)(hx:x∈K):x∈tsupport κ:=subset_tsupport _ (ne_of_gt (zero_lt_one.trans_le (one x hx)))
  have a:(∫x in K,|curveLevi h x u|)≤∫x,κ x*curveLevi h x u:=by
    rw [←integral_indicator km];apply integral_mono_of_nonneg
    · exact ae_of_all _ fun x=>indicator_nonneg (fun _ _=>abs_nonneg _) x
    · exact bound
    · apply ae_of_all;intro x;by_cases k:x∈K
      · have pos':=pos x (inside x k);rw [indicator_of_mem k,abs_of_nonneg pos']
        exact le_mul_of_one_le_left pos' (one x k)
      · rw [indicator_of_notMem k];by_cases ne:x∈tsupport κ
        · exact mul_nonneg (nn x) (pos x ne)
        · change 0≤κ x*_;rw [image_eq_zero_of_notMem_tsupport ne,zero_mul]
  apply a.trans;rw [curve_parts κ h u ks hs kc]
  have b:Integrable (fun x=>curveLevi κ x u*h x) volume:=((levi_smooth ks u).continuous.mul hs.continuous).integrable_of_hasCompactSupport (levi_compact kc u).mul_right
  calc (∫x,curveLevi κ x u*h x)≤∫x,M*|curveLevi κ x u|:=by
         apply integral_mono b (integralK.const_mul M);intro x;by_cases ne:x∈tsupport κ
         · calc _≤|curveLevi κ x u*h x|:=le_abs_self _
                _≤_:=by change |curveLevi κ x u*h x|≤M*|curveLevi κ x u|;rw [abs_mul,mul_comm M];exact mul_le_mul_of_nonneg_left (height x ne) (abs_nonneg _)
         · simp [levi_off ne u]
       _=C:=integral_const_mul ..
end EAC.ResultI.Weighted15.Divisor16.AffineSlice
end

