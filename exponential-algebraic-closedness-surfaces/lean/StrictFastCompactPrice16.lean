module
public import StrictFastSmoothGain16
@[expose] public section
noncomputable section
set_option maxHeartbeats 800000
open Set Filter Topology Metric Function MeasureTheory Real Complex
open scoped Classical ENNReal ComplexConjugate ContDiff
namespace EAC.ResultI.Weighted15.Divisor16.AffineSlice
open Fan StrictCone StrictCone.Freeze15 Block16
variable {n:ℕ}{V:Set (Point n)}{J:Type*}[Fintype J][Nonempty J]
theorem principal_continuous (w:WeightedContact V)(A:J→Row n){x:Plane}(h:pairVec x∈w.O):
    ContinuousAt (principalHeight w A) x:=by
  apply ContinuousAt.finset_sup'_apply Finset.univ_nonempty;intro j _
  have c:Continuous (fun z:Vec n=>(lin (A j) z).re):=by unfold lin;fun_prop
  exact c.continuousAt.comp ((sheet_analytic w h).continuousAt.comp pair_sm.continuous.continuousAt)
theorem compact_error {K:Set Plane}(kc:IsCompact K)(F G u:Plane→ℝ)(fc:ContinuousOn F K)
    (gc:ContinuousOn G K)(uc:ContinuousOn u K)(off:∀x∉K,u x=0){δ:ℝ}
    (bound:∀x∈K,|F x-G x|≤δ):
    |(∫x,F x*u x)-(∫x,G x*u x)|≤δ*(∫x in K,|u x|):=by
  have eq(f:Plane→ℝ):(∫x in K,f x*u x)=∫x,f x*u x:=setIntegral_eq_integral_of_forall_compl_eq_zero (fun x nx=>by rw [off x nx,mul_zero])
  have fi:IntegrableOn (fun x=>F x*u x) K volume:=(fc.mul uc).integrableOn_compact kc
  have gi:IntegrableOn (fun x=>G x*u x) K volume:=(gc.mul uc).integrableOn_compact kc
  rw [←eq F,←eq G,←integral_sub fi gi,←integral_const_mul]
  calc _≤∫x in K,|F x*u x-G x*u x|:=abs_integral_le_integral_abs
       _≤_:=by
        apply setIntegral_mono_on (ContinuousOn.integrableOn_compact kc ((fc.mul uc).sub (gc.mul uc)).abs) ((uc.abs.integrableOn_compact kc).const_mul δ) kc.measurableSet
        intro x hx;change |F x*u x-G x*u x|≤δ*|u x|;rw [←sub_mul,abs_mul];exact mul_le_mul_of_nonneg_right (bound x hx) (abs_nonneg _)
theorem compact_max {K:Set Plane}(kc:IsCompact K)(f:Plane→ℝ)(fc:ContinuousOn f K):
    ∃m≥0,∀x∈K,|f x|≤m:=by
  obtain ⟨m,hm⟩:=kc.bddAbove_image fc.abs
  exact ⟨max 0 m,le_max_left ..,fun x hx=>(hm (mem_image_of_mem _ hx)).trans (le_max_right ..)⟩
theorem multiply_budget {K:Set Plane}(kc:IsCompact K)(f g:Plane→ℝ)(fc:ContinuousOn f K)(gc:ContinuousOn g K)
    {m C:ℝ}(mp:0≤m)(fb:∀x∈K,|f x|≤m)(gb:(∫x in K,|g x|)≤C):
    (∫x in K,|f x*g x|)≤m*C:=by
  calc _≤∫x in K,m*|g x|:=by
         apply setIntegral_mono_on (((fc.mul gc).abs).integrableOn_compact kc) ((gc.abs.integrableOn_compact kc).const_mul m) kc.measurableSet
         intro x hx;change |f x*g x|≤m*|g x|;rw [abs_mul];exact mul_le_mul_of_nonneg_right (fb x hx) (abs_nonneg _)
       _=m*(∫x in K,|g x|):=integral_const_mul ..
       _≤_:=mul_le_mul_of_nonneg_left gb mp
end EAC.ResultI.Weighted15.Divisor16.AffineSlice
end

