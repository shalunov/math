module
public import StrictFastCompactPrice16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1200000
open Set Filter Topology Metric Function MeasureTheory Real Complex
open scoped Classical ENNReal ComplexConjugate ContDiff
namespace EAC.ResultI.Weighted15.Divisor16.AffineSlice
open Fan
theorem adjoint_price {K:Set Plane}(kc:IsCompact K)(u:Plane)(v:Plane→ℝ)(vs:ContDiff ℝ ∞ v)(vk:tsupport v⊆K)
    (p q:ℝ→Plane→ℝ)(hs hq:Plane→ℝ)(sh:ContinuousOn hs K)(sm:∀e,ContDiff ℝ ∞ (p e)∧ContDiff ℝ ∞ (q e))
    {l m C:ℝ}(lp:0≤l)(mp:0≤m)(cp:0≤C)
    (prices:∀ε>0,∀x∈K,|p ε x-hs x|≤ε*l ∧ |q ε x-hq x|≤ε*m)
    (budget:∀ε>0,ε≤1→(∫x in K,|curveLevi (p ε) x u|)≤C):
    ∃M≥0,∀τ>0,∃T≥0,∀ε>0,ε≤1→
    |(∫x,q ε x*(v x*curveLevi (p ε) x u))-
       (∫x,hs x*curveLevi (fun z=>q τ z*v z) x u)|≤(ε+τ)*M+ε*T:=by
  obtain ⟨m₀,mp₀,bv⟩:=compact_max kc v vs.continuous.continuousOn
  refine ⟨m*(m₀*C),by positivity,?_⟩;intro τ tp
  let ψ:=fun x=>q τ x*v x
  have ps:ContDiff ℝ ∞ ψ:=(sm τ).2.mul vs
  have pk:tsupport ψ⊆K:=tsupport_mul_subset_right.trans vk
  have pc:HasCompactSupport ψ:=kc.of_isClosed_subset (isClosed_tsupport _) pk
  let T:=l*(∫x in K,|curveLevi ψ x u|)
  have posT:0≤T:=mul_nonneg lp (integral_nonneg fun _=>abs_nonneg _)
  refine ⟨T,posT,?_⟩;intro ε ep e1
  let g:=fun x=>curveLevi (p ε) x u
  have gc:Continuous g:=(levi_smooth (sm ε).1 u).continuous
  have ve:∀x∉K,v x=0:=fun x nx=>image_eq_zero_of_notMem_tsupport (fun h=>nx (vk h))
  have err:∀x∈K,|q ε x-q τ x|≤(ε+τ)*m:=by
    intro x hx
    calc _ ≤ |q ε x-hq x|+|q τ x-hq x|:=abs_sub_le (q ε x) (hq x) (q τ x) |>.trans_eq (by rw [abs_sub_comm (hq x)])
         _ ≤ ε*m+τ*m:=add_le_add (prices ε ep x hx).2 (prices τ tp x hx).2
         _ = _:=by ring
  have first:=compact_error kc (q ε) (q τ) (fun x=>v x*g x) (sm ε).2.continuous.continuousOn (sm τ).2.continuous.continuousOn
    (vs.continuous.mul gc).continuousOn (fun x hx=>by rw [ve x hx,zero_mul]) err
  have cap:=multiply_budget kc v g vs.continuous.continuousOn gc.continuousOn mp₀ bv (budget ε ep e1)
  have f:=first.trans (mul_le_mul_of_nonneg_left cap (mul_nonneg (add_nonneg ep.le tp.le) mp))
  have p2:=compact_error kc (p ε) hs (fun x=>curveLevi ψ x u) (sm ε).1.continuous.continuousOn sh (levi_smooth ps u).continuous.continuousOn
    (fun x hx=>levi_off (fun h=>hx (pk h)) u) (fun x hx=>(prices ε ep x hx).1)
  have sw:(∫x,q τ x*(v x*g x))=(∫x,p ε x*curveLevi ψ x u):=by
    calc _=∫x,ψ x*curveLevi (p ε) x u:=by apply integral_congr_ae;filter_upwards with x;dsimp [ψ,g];ring
         _=∫x,curveLevi ψ x u*p ε x:=curve_parts ψ (p ε) u ps (sm ε).1 pc
         _=_:=by apply integral_congr_ae;filter_upwards with x;ring
  calc _≤|(∫x,q ε x*(v x*g x))-(∫x,q τ x*(v x*g x))|+|(∫x,q τ x*(v x*g x))-(∫x,hs x*curveLevi ψ x u)|:=abs_sub_le .. 
       _≤((ε+τ)*m)*(m₀*C)+(ε*l)*(∫x in K,|curveLevi ψ x u|):=add_le_add f (sw ▸ p2)
       _=_:=by dsimp [T];ring
end EAC.ResultI.Weighted15.Divisor16.AffineSlice
end
