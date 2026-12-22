module
public import WeightedAmbientPartition16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
theorem compact_color {X L:Set Plane}(xc:IsCompact X)
    (localClass:∀q∈X,∀ᶠy in 𝓝 q,y∈X→(y∈L↔q∈L)):
    ∃h:Plane→ℝ,ContDiff ℝ 2 h ∧(∀q,0≤h q) ∧ ∀q∈X,h =ᶠ[𝓝 q] fun _=>if q∈L then 1 else 0:=by
  let U(x:X):Set Plane:={q | q∈X→(q∈L↔x.val∈L)}
  obtain ⟨J,ρ,ok,one⟩:=physical_partition xc U (fun x=>localClass x x.property)
  let f(j:J)(q:Plane):ℝ:=if j.val.val∈L then ρ j q else 0
  let h(q:Plane):ℝ:=∑j:J,f j q
  refine ⟨h,ContDiff.sum (fun j _=>?_),fun q=>Finset.sum_nonneg (fun j _=>?_),?_⟩
  · by_cases n:j.val.val∈L <;>simp [f,n,(ok j).1,contDiff_const]
  · by_cases n:j.val.val∈L <;>simp [f,n,(ok j).2.2.2 q]
  · intro q qm
    have localEq(j:J):∀ᶠy in 𝓝 q,f j y=if q∈L then ρ j y else 0:=by
      by_cases m:j.val.val∈L <;>by_cases n:q∈L
      · simp [f,m,n]
      · have out:q∉tsupport (ρ j):=fun t=>n (((ok j).2.2.1 t qm).2 m)
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp out] with y yy;simpa [f,m,n] using yy
      · have out:q∉tsupport (ρ j):=fun t=>m (((ok j).2.2.1 t qm).1 n)
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp out] with y yy;simpa [f,m,n] using yy.symm
      · simp [f,m,n]
    filter_upwards [eventually_all.mpr localEq,one q qm] with y e o
    by_cases n:q∈L
    · simpa only [h,e,if_pos n] using o
    · simp only [h,e,if_neg n,Finset.sum_const_zero]
end EAC.ResultI.Weighted15.Divisor16
end
