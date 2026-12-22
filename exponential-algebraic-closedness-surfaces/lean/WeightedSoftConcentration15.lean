module
public import WeightedKernelCollapse15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Fan
variable {e n:ℕ}

/-- No quantitative relationship between the smoothing scale and the
algebraic-neighborhood radius is imposed. The entire genuine graph area
weighted by normalized soft-wall kernels loses its mass on every proper cut. -/
theorem projected_exp_cut (S:Set (Vec n)) (pr:ClosedPrime S) (up:¬AtLeast S id (e+1)) (π:Vec n→Vec e)
    (B:TraceBank S π) (p:Fin e→MvPolynomial (Fin n) ℂ) (K:Set (Vec n)) (compact:IsCompact K)
    (A:Finset (Fin e)) (f:MvPolynomial (Fin n) ℂ) (nf:∃x∈S,eval x f≠0)
    (ε δ:ℕ→ℝ) (ep:∀m,0<ε m) (el:Tendsto ε atTop (𝓝 0)) (dl:Tendsto δ atTop (𝓝 0)):
    let Z:=fun m=>K∩{x | ‖eval x f‖≤δ m}
    Tendsto (fun m=>∑'a:B.Index,∫⁻v in B.piece (Z m) a,bankJac p (B.g a.1 a.2) v^2*
      ENNReal.ofReal (envelope A (fun _=>ε m) (projected p (B.g a.1 a.2) v))) atTop (𝓝 0):=by
  intro Z
  obtain ⟨G,H,gn,rel⟩:=cut_multiple S pr up p f nf
  obtain ⟨N,nh⟩:=compact.exists_bound_of_continuousOn H.continuous_eval.continuousOn
  obtain ⟨R₀,br⟩:=compact.exists_bound_of_continuousOn (continuous_pi (fun j=>(p j).continuous_eval)).continuousOn
  let c:=max 0 N
  let R:=max 0 R₀
  let T:=fun m=>{y:Vec e | ‖eval y G‖≤δ m*c}
  let h:=fun m y=>kernelN R A (ε m) y*(T m).indicator (fun _=>1) y
  have hm m:Measurable (h m):=(ENNReal.measurable_ofReal.comp (kernel_meas ..)).mul (measurable_const.indicator ((isClosed_le G.continuous_eval.norm continuous_const).measurableSet))
  have zm m:MeasurableSet (Z m):=compact.isClosed.measurableSet.inter (isClosed_le f.continuous_eval.norm continuous_const).measurableSet
  obtain ⟨D,bd⟩:=trace_projected_kernel S pr up p
  have b (m): (∑'a:B.Index,∫⁻v in B.piece (Z m) a,bankJac p (B.g a.1 a.2) v^2*
      ENNReal.ofReal (envelope A (fun _=>ε m) (projected p (B.g a.1 a.2) v)))≤D*(∫⁻w,h m w):=by
    refine le_trans (le_of_eq (tsum_congr (fun a=>?_))) (bd π B (Z m) (zm m) _ (hm m))
    apply setLIntegral_congr_fun (B.piece_meas (zm m) a);intro v hv
    let x:=B.g a.1 a.2 v
    have xs:x∈S:=B.graphs.2.2.1 a hv.1
    have hk:x∈K:=hv.2.1
    let y:=projected p (B.g a.1 a.2) v
    have val:eval y G=eval x f*eval x H:=rel _ xs
    have xy : y∈T m:=by
      change ‖eval y G‖≤δ m*c
      rw [val,norm_mul]
      apply mul_le_mul hv.2.2 ((nh x hk).trans (le_max_right ..)) (norm_nonneg _) ((norm_nonneg _).trans hv.2.2)
    have yr:‖y‖≤R:=(br x hk).trans (le_max_right ..)
    change _*ENNReal.ofReal (envelope A _ y)=_*h m y
    simp only [h,kernelN,indicator_of_mem xy,mul_one,kernel_on_box R A _ y yr]
  have con:Tendsto (fun m=>∫⁻w,h m w) atTop (𝓝 0):=kernel_sublevel R (le_max_left ..) A G gn ε _ ep el (by simpa using dl.mul_const c)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (g:=fun _ : ℕ=>(0:ℝ≥0∞)) tendsto_const_nhds
    (by simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a:=(D:ℝ≥0∞)) con (Or.inr (by simp)))
    (fun _=>bot_le) b
end EAC.ResultI.Weighted15.Fan
end
