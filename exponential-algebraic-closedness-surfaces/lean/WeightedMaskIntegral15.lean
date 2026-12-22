module
public import WeightedMaskJet15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ContDiff
namespace EAC.ResultI.Weighted15
variable {X:Type*} [MeasurableSpace X]

theorem mask_integral_limit (μ:Measure X) (T:X→ℝ) (mt:Measurable T) (f:X→ℂ) (fi:Integrable f μ):
    Tendsto (fun m:ℕ=>∫x,(logMask ((m:ℝ)+1) (T x):ℂ)*f x ∂μ) atTop (𝓝 (∫x in {x|T x≠0},f x ∂μ)):=by
  let Z: Set X:={x|T x≠0}
  have mz:MeasurableSet Z:=(measurableSet_singleton (0:ℝ)).preimage mt |>.compl
  have me (m:ℕ):AEStronglyMeasurable (fun x=>(logMask ((m:ℝ)+1) (T x):ℂ)*f x) μ:=
    ((Complex.continuous_ofReal.comp (logMask_smooth (by positivity)).continuous).measurable.comp mt).aestronglyMeasurable.mul fi.aestronglyMeasurable
  have b (m:ℕ) (x):‖(logMask ((m:ℝ)+1) (T x):ℂ)*f x‖≤‖f x‖:=by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (logMask_range ..).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (logMask_range ..).2
  have lim (x):Tendsto (fun m:ℕ=>(logMask ((m:ℝ)+1) (T x):ℂ)*f x) atTop (𝓝 (Z.indicator f x)):=by
    have h:=(Complex.continuous_ofReal.continuousAt.tendsto.comp (logMask_limit (T x))).mul_const (f x)
    by_cases yes:T x=0 <;>simpa [Function.comp_def,Z,yes] using h
  rw [←integral_indicator mz]
  exact tendsto_integral_of_dominated_convergence (fun x=>‖f x‖) me fi.norm (fun m=>ae_of_all _ (b m)) (ae_of_all _ lim)

theorem mask_slope_integral_limit (μ:Measure X) (T:X→ℝ) (mt:Measurable T) (f:X→ℂ) (fm:AEStronglyMeasurable f μ)
    (fi:Integrable (fun x=>‖f x‖/|T x|) μ):
    Tendsto (fun m:ℕ=>∫x,((deriv (logMask ((m:ℝ)+1)) (T x):ℝ):ℂ)*f x ∂μ) atTop (𝓝 0):=by
  obtain ⟨C,cp,b⟩:=logMask_gradient
  let d:=fun (m:ℕ) (x:X)=>deriv (logMask ((m:ℝ)+1)) (T x)
  have sm (m:ℕ):Continuous (deriv (logMask ((m:ℝ)+1))):=(contDiff_infty_iff_deriv.mp (logMask_smooth (by positivity))).2.continuous
  have me (m:ℕ):AEStronglyMeasurable (fun x=>(d m x:ℂ)*f x) μ:=((Complex.continuous_ofReal.comp (sm m)).measurable.comp mt).aestronglyMeasurable.mul fm
  have dom (m:ℕ) (x):‖(d m x:ℂ)*f x‖≤C*(‖f x‖/|T x|):=by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    calc _≤((C/((m:ℝ)+1))/|T x|)*‖f x‖:=mul_le_mul_of_nonneg_right (b _ (by positivity) _) (norm_nonneg _)
         _≤(C/|T x|)*‖f x‖:=by gcongr;exact div_le_self cp.le (by linarith [Nat.cast_nonneg (α:=ℝ) m])
         _=_:=by ring
  have pt (x):Tendsto (fun m:ℕ=>(d m x:ℂ)*f x) atTop (𝓝 0):=by simpa [d] using (Complex.continuous_ofReal.continuousAt.tendsto.comp (maskGrad_limit (T x))).mul_const (f x)
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence (fun x=>C*(‖f x‖/|T x|)) me (fi.const_mul _) (fun m=>ae_of_all _ (dom m)) (ae_of_all _ pt)
end EAC.ResultI.Weighted15
end
