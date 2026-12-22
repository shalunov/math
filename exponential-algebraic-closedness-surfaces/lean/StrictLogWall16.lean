module
public import OrdinaryLogMean16
public import StrictOrdinaryWallZero16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module MeasureTheory
open scoped Classical Interval
namespace EAC.ResultI.StrictCone.Newton16
def complexMean (F:ℝ→ℂ)(T:ℝ):ℂ:=T⁻¹ • (∫s in 0..T,F s)
/-- A shrinking-width wall term remains zero for the full continuous
logarithmic Cesàro orbit; the early finite interval is not silently omitted. -/
theorem complexMean_zero {F:ℝ→ℂ}(z:Tendsto F atTop (𝓝 0)):
    Tendsto (complexMean F) atTop (𝓝 0):=by
  rw [Metric.tendsto_atTop] at z ⊢
  intro η hp
  obtain ⟨R,tail⟩:=z (η/2) (by positivity)
  let a:=max R 0
  let h:=∫s in 0..a,F s
  have hn:Tendsto (fun T:ℝ=>T⁻¹*‖h‖) atTop (𝓝 0):=by simpa using (tendsto_inv_atTop_zero (𝕜:=ℝ)).mul_const ‖h‖
  obtain ⟨r,rbd⟩:=(Metric.tendsto_atTop.mp hn) (η/2) (by positivity)
  refine ⟨max (max r a) 1,?_⟩;intro T big
  have ar:a≤T:=(le_max_right r a).trans ((le_max_left ..).trans big)
  have rr:r≤T:=(le_max_left r a).trans ((le_max_left ..).trans big)
  have tp:0<T:=(show (0:ℝ)<1 by norm_num).trans_le ((le_max_right ..).trans big)
  have an:0≤a:=le_max_right .. 
  rw [dist_zero_right,complexMean,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr tp)]
  by_cases ii:IntervalIntegrable F volume 0 T
  · have h1:=ii.mono_set (c:=0) (d:=a) (by rw [uIcc_of_le an,uIcc_of_le tp.le];exact Icc_subset_Icc_right ar)
    have h2:=ii.mono_set (c:=a) (d:=T) (by rw [uIcc_of_le ar,uIcc_of_le tp.le];exact Icc_subset_Icc_left an)
    have ub:‖(∫t in a..T,F t)‖≤η/2*(T-a):=by
      have v:=intervalIntegral.norm_integral_le_of_norm_le_const (f:=F) (a:=a) (b:=T) (C:=η/2) (fun u hu=>by
        rw [uIoc_of_le ar] at hu
        simpa only [dist_zero_right] using (tail u ((le_max_left ..).trans hu.1.le)).le)
      simpa only [abs_of_nonneg (sub_nonneg.mpr ar)] using v
    rw [←intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have early:T⁻¹*‖h‖<η/2:=by simpa only [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (inv_nonneg.mpr tp.le) (norm_nonneg _))] using rbd T rr
    have mid:T⁻¹*(η/2*(T-a))≤η/2:=by
      calc _ ≤ T⁻¹*(η/2*T):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (inv_nonneg.mpr tp.le)
           _=_:=by field_simp
    exact (mul_le_mul_of_nonneg_left (norm_add_le ..) (inv_nonneg.mpr tp.le)).trans_lt (by rw [mul_add];nlinarith [mul_le_mul_of_nonneg_left ub (inv_nonneg.mpr tp.le)])
  · rw [intervalIntegral.integral_undef ii,norm_zero,mul_zero];exact hp
theorem logWidth_zero {F:ℝ→ℂ}(z:Tendsto F (𝓝[>]0) (𝓝 0))(U:Ultrafilter ℕ)(late:(U:Filter ℕ)≤atTop):
    Tendsto (fun k:ℕ=>complexMean (fun s=>F (Real.exp (-s))) ((k:ℝ)+1)) U (𝓝 0):=by
  have ze:Tendsto (fun s:ℝ=>Real.exp (-s)) atTop (𝓝[>]0):=Real.tendsto_exp_atBot_nhdsGT.comp tendsto_neg_atTop_atBot
  have inf:Tendsto (fun k:ℕ=>(k:ℝ)+1) (U:Filter ℕ) atTop:=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).mono_left late
  exact (complexMean_zero (z.comp ze)).comp inf
end EAC.ResultI.StrictCone.Newton16
end
