module
public import StrictFastSlotBudget16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1600000
open Set Filter Topology Metric Function MeasureTheory Real Complex
open scoped Classical ENNReal ComplexConjugate ContDiff
namespace EAC.ResultI.Weighted15.Divisor16.AffineSlice
open Fan
theorem four_price {K:Set Plane}(kc:IsCompact K)(χ:Plane→ℝ)(cs:ContDiff ℝ ∞ χ)(cc:HasCompactSupport χ)(sk:tsupport χ⊆K)(c:ℂ)
    (p q:ℝ→Plane→ℝ)(hs hq:Plane→ℝ)(sh:ContinuousOn hs K)(sm:∀e,ContDiff ℝ ∞ (p e)∧ContDiff ℝ ∞ (q e))
    {l m:ℝ}(lp:0≤l)(mp:0≤m)(prices:∀ε>0,∀x∈K,|p ε x-hs x|≤ε*l ∧ |q ε x-hq x|≤ε*m)
    (cap:∀j:Fin 4,∃C≥0,∀ε>0,ε≤1→(∫x in K,|curveLevi (p ε) x (-(steps c j),1)|)≤C)
    {a:ℝ}(ap:0<a)(gain:∀ᶠε:ℝ in 𝓝[>]0,a≤∫x:Plane,q ε x*∑j:Fin 4,coeff c χ x j*curveLevi (p ε) x (-(steps c j),1)):
    ∀ᶠτ:ℝ in 𝓝[>]0,a/2≤∑j:Fin 4,∫x:Plane,hs x*curveLevi (fun z=>q τ z*coeff c χ z j) x (-(steps c j),1):=by
  classical
  let v:=fun (j:Fin 4)(x:Plane)=>coeff c χ x j
  let u:=fun (j:Fin 4)=>((-(steps c j),1):Plane)
  let f:=fun ε (j:Fin 4)=>∫x:Plane,q ε x*(v j x*curveLevi (p ε) x (u j))
  let H:=fun τ (j:Fin 4)=>∫x:Plane,hs x*curveLevi (fun z=>q τ z*v j z) x (u j)
  have E(j:Fin 4):∃M≥0,∀τ:ℝ,0<τ→∃T≥0,∀ε>0,ε≤1→|f ε j-H τ j|≤(ε+τ)*M+ε*T:=by
    obtain ⟨C,cp,cd⟩:=cap j
    have vk:tsupport (v j)⊆K:=by
      apply closure_minimal _ kc.isClosed;intro x hx;by_contra nx
      exact hx (coeff_off c (fun h=>nx (sk h)) j)
    exact adjoint_price kc (u j) (v j) (coeff_smooth c cs j) vk p q hs hq sh sm lp mp cp prices cd
  choose M hm B using E
  have sums(ε:ℝ):(∫x:Plane,q ε x*∑j:Fin 4,v j x*curveLevi (p ε) x (u j))=∑j:Fin 4,f ε j:=by
    simp_rw [Finset.mul_sum];apply integral_finsetSum;intro j _
    exact ((sm ε).2.continuous.mul ((coeff_smooth c cs j).continuous.mul (levi_smooth (sm ε).1 (u j)).continuous)).integrable_of_hasCompactSupport
      ((coeff_compact c cc j).mul_right.mul_left)
  have est(τ:ℝ)(tp:0<τ):a≤(∑j,H τ j)+τ*(∑j,M j):=by
    choose T _ hT using fun j=>B j τ tp
    have lim:Tendsto (fun ε:ℝ=>(∑j,H τ j)+(ε+τ)*(∑j,M j)+ε*(∑j,T j)) (𝓝[>]0) (𝓝 ((∑j,H τ j)+τ*(∑j,M j))):=by
      have t:Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa only [id_eq,zero_add,zero_mul,add_zero] using ((tendsto_const_nhds (x:=(∑j,H τ j))).add ((t.add_const τ).mul_const (∑j,M j))).add (t.mul_const (∑j,T j))
    apply ge_of_tendsto lim
    filter_upwards [gain,self_mem_nhdsWithin,(show ∀ᶠε:ℝ in 𝓝[>]0, ε<1 from mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num)))] with ε lo ep eo
    have ht:=Finset.sum_le_sum (s:=Finset.univ) (fun (j:Fin 4) _=>(le_abs_self (f ε j-H τ j)).trans (hT j ε ep eo.le))
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at ht
    change a≤∫x:Plane,q ε x*∑j:Fin 4,v j x*curveLevi (p ε) x (u j) at lo
    rw [sums] at lo;linarith
  have small:∀ᶠτ:ℝ in 𝓝[>]0,τ*(∑j,M j)<a/2:=by
    apply (show Tendsto (fun τ:ℝ=>τ*(∑j,M j)) (𝓝[>]0) (𝓝 0) from by have h:Tendsto (fun τ:ℝ=>τ*(∑j,M j)) (𝓝[>]0) (𝓝 ((0:ℝ)*(∑j,M j))):=(continuousAt_id.mul_const _).continuousWithinAt.tendsto;simpa only [zero_mul] using h).eventually_lt_const (by positivity)
  filter_upwards [self_mem_nhdsWithin,small] with τ tp st
  exact le_of_lt (by linarith [est τ tp] : a/2<∑j,H τ j)
end EAC.ResultI.Weighted15.Divisor16.AffineSlice
end


