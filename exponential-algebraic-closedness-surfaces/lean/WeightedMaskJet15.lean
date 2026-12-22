module
public import WeightedLogMask15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ContDiff
namespace EAC.ResultI.Weighted15
open StrictCone (axis)
variable {n:ℕ}
def timeScalar (h:ℝ→ℝ) (x:Vec (n+1)):ℂ:=(h (timeIm x):ℝ)
theorem timeScalar_smooth {h:ℝ→ℝ} (hs:ContDiff ℝ ∞ h):Smooth (timeScalar (n:=n) h):=Complex.ofRealCLM.contDiff.comp (hs.comp timeIm.contDiff)
theorem dz_timeScalar {h:ℝ→ℝ} (hs:ContDiff ℝ ∞ h) (i:Fin (n+1)) (x:Vec (n+1)):
    dz i (timeScalar h) x=if i=0 then (-Complex.I/2)*((deriv h (timeIm x):ℝ):ℂ) else 0:=by
  rw [dz_wop]
  have d (v:Vec (n+1)):dir v (timeScalar h) x=(deriv h (timeIm x)*timeIm v:ℝ):=by
    change dir v (fun y=>((h∘timeIm) y:ℂ)) x=_
    rw [dir_ofReal (h∘timeIm) (hs.comp timeIm.contDiff)]
    have der:=((hs.differentiable (by simp) (timeIm x)).hasDerivAt).comp_hasFDerivAt x timeIm.hasFDerivAt
    dsimp only;rw [der.fderiv];rfl
  unfold wop;simp only [d]
  have a:timeIm (axis i)=0:=by change (axis i 0).im=0;by_cases hi:i=0 <;>simp [StrictCone.axis,hi,eq_comm]
  have b:timeIm (Complex.I • axis i)=(if i=0 then 1 else 0):=by change (Complex.I*axis i 0).im=_;by_cases hi:i=0 <;>simp [StrictCone.axis,hi,eq_comm]
  rw [a,b];split_ifs <;>simp <;>ring
theorem maskGrad_limit (x:ℝ):Tendsto (fun m:ℕ=>deriv (logMask ((m:ℝ)+1)) x) atTop (𝓝 0):=by
  obtain ⟨C,cp,bd⟩:=logMask_gradient
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have lim:Tendsto (fun m:ℕ=>(C/((m:ℝ)+1))/|x|) atTop (𝓝 0):=by
    simpa only [Fan.width,←div_eq_mul_inv,mul_one_div,mul_zero,zero_mul,zero_div] using (Fan.width_lim.const_mul C).div_const |x|
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (g:=fun _:ℕ=>(0:ℝ)) tendsto_const_nhds lim (fun _=>norm_nonneg _) (fun m=>bd _ (by positivity) x)
end EAC.ResultI.Weighted15
end
