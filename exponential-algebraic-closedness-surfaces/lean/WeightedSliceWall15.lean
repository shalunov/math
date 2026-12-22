module
public import WeightedSurfaceBound15
public import WeightedDisplacedSlice15
public import WeightedCurrentDilation15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ENNReal ComplexConjugate
namespace EAC.ResultI.Weighted15.Fan
variable {n:ℕ} {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem slice_wall_limit {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id 3) {π:Vec n→Vec 2} (bank:TraceBank S π)
    (cl:CycleClosed S π) (f:Vec (n+1)→ℂ) (fs:Smooth f) (fc:HasCompactSupport f)
    (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) (a b:ℕ→ℝ)
    (ap:∀m,0<a m) (bp:∀m,0<b m) (al:Tendsto a atTop (𝓝 0)) (bl:Tendsto b atTop (𝓝 0)):
    Tendsto (fun m=>∫t:ℝ,leviAction S π emptyRows emptyRows (f∘timePair (t:ℂ)) (wall A (a m)) (wall B (b m))) atTop
       (𝓝 (∫t:ℝ,wallCurrent S π emptyRows emptyRows (f∘timePair (t:ℂ)) A B)):=by
  let K:=tailVec '' tsupport f
  let T:=(fun y:Vec (n+1)=>(y 0).re) '' tsupport f
  have kc:IsCompact K:=fc.image (continuous_iff_continuousAt.mpr fun y=>(tail_analytic y).continuousAt)
  have tc:IsCompact T:=fc.image (Complex.continuous_re.comp (continuous_apply 0))
  have spatial (t:ℝ) (z:Vec n) (no:z∉K):f (timePair (t:ℂ) z)=0:=image_eq_zero_of_notMem_tsupport (fun mem=>no ⟨_,mem,rfl⟩)
  have temporal (t:ℝ) (no:t∉T) (z:Vec n):f (timePair (t:ℂ) z)=0:=image_eq_zero_of_notMem_tsupport (fun mem=>no ⟨_,mem,rfl⟩)
  let h:=fun t:ℝ=>f∘timePair (t:ℂ)
  have smooth (t):Smooth (h t):=by
    apply fs.comp;apply contDiff_pi.mpr;intro j;refine Fin.cases contDiff_const (fun i=>?_) j
    exact (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin n=>ℂ) i).contDiff
  have compact (t):HasCompactSupport (h t):=HasCompactSupport.of_support_subset_isCompact kc (fun z hz=>by_contra fun no=>hz (spatial t z no))
  let F:=fun (m:ℕ) (t:ℝ)=>leviAction S π emptyRows emptyRows (h t) (wall A (a m)) (wall B (b m))
  have cont (m):Continuous (F m):=by
    let A':=displace A (fun _=>0);let B':=displace B (fun _=>0)
    have q:Continuous (fun t:ℝ=>timeAction S π f (wall A' (a m)) (wall B' (b m)) (t:ℂ)):=
      (timeAction_continuous S pr up π _ _ _ fs.continuous fc (wall_smooth ..) (wall_smooth ..)).comp Complex.continuous_ofReal
    exact q.congr (fun t=>real_time_action ..)
  obtain ⟨M,ub⟩:=fc.exists_bound_of_continuousOn fs.continuous.continuousOn
  have bound (y):‖f y‖≤max 0 M:=by
    by_cases yes:y∈tsupport f
    · exact (ub y yes).trans (le_max_right ..)
    · rw [image_eq_zero_of_notMem_tsupport yes,norm_zero];exact le_max_left .. 
  obtain ⟨C,cn,bd⟩:=surface_sup_bound pr up A B K kc
  let dom:=T.indicator (fun _=>max 0 M*C)
  have integ:Integrable dom volume:= (integrable_indicator_iff tc.isClosed.measurableSet).mpr (integrableOn_const tc.measure_ne_top)
  have major (m t):‖F m t‖≤dom t:=by
    by_cases yes:t∈T
    · rw [show dom t=max 0 M*C from Set.indicator_of_mem yes _]
      exact bd π bank _ _ (ap m) (bp m) _ (smooth t).continuous _ (le_max_left ..) (fun z=>bound _) (spatial t)
    · have no:h t=fun _=>0:=funext (temporal t yes)
      simp [F,no,leviAction,cycleCoeff_zero,dom,yes]
  exact tendsto_integral_of_dominated_convergence dom (fun m=>(cont m).aestronglyMeasurable) integ (fun m=>ae_of_all _ (major m))
    (ae_of_all _ fun t=>wall_current_limit S pr up π cl _ _ _ (smooth t) (compact t) A B a b ap bp al bl)
end EAC.ResultI.Weighted15.Fan
end
