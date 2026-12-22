module
public import StrictPhysicalEquation15
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Phase15
open StrictCone StrictCone.Freeze15 Return14 Normal14
variable {n d:ℕ} {V:Set (Point n)} {J:Type} [Fintype J]
theorem punctured_regular_centers (v:Fin d→ℝ) (g:J→Vec (d+1)→ℂ)
    (an:∀j,AnalyticAt ℂ (g j) (center v)) (non:∀j,¬(g j=ᶠ[𝓝 (center v)] fun _=>0)):
    ∀ᶠ c in 𝓝 v,∃ᶠ b in 𝓝 c,∀ᶠ z in 𝓝 (center b),z 0≠0→∀j,g j z≠0:=by
  choose k u au fac tr using fun j=>maximal_axis_factor (g j) (center v) 0 (by simp [Freeze15.center]) (an j) (non j)
  let f (j:J):Vec d→ℂ:=u j ∘ boundaryInclusion d
  have af (j):AnalyticAt ℂ (f j) (imagCenter v):=(au j).comp (g:=u j) (f:=boundaryInclusion d) ((boundaryInclusion d).analyticAt _)
  have near:∀ᶠ w in 𝓝 (imagCenter v),∀j,AnalyticAt ℂ (f j) w:=eventually_all.mpr fun j=>(af j).eventually_analyticAt
  obtain ⟨r,rp,good⟩:=Metric.mem_nhds_iff.mp near
  have freq:=countable_imaginary_near v f rp (fun j w hw=>good hw j) (fun j=>vertical_trace_nonzero (u j) v (tr j))
  have datum:∀ᶠ b in 𝓝 v,∀j,AnalyticAt ℂ (u j) (center b) ∧∀ᶠ z in 𝓝 (center b),g j z=z 0^(k j)*u j z:=
    centers_cont.continuousAt.tendsto.eventually (eventually_all.mpr (fun j=>(au j).eventually_analyticAt.and (fac j).eventually_nhds))
  filter_upwards [freq,datum.eventually_nhds] with c fr dt
  apply fr.mp;filter_upwards [dt] with b da hit
  have each (j):∀ᶠ z in 𝓝 (center b),z 0≠0→g j z≠0:=by
    filter_upwards [(da j).2,(da j).1.continuousAt.eventually_ne (hit j)] with z e nz ht
    exact e.trans_ne (mul_ne_zero (pow_ne_zero _ ht) nz)
  exact (eventually_all.mpr each).mono fun z h ht j=>h j ht

/-- Each physical chart coordinate is a simple algebraic root throughout a common
punctured neighborhood of generic imaginary centers. Their polynomial equations are
fixed BEFORE moving the center, and come from the actual dimension-two base. -/
theorem physical_root_charts (surf:Surface V) (w:WeightedContact V) (onB:w.onBase)
    (v:Fin 2→ℝ) (hy:imagCenter v∈w.O):
    ∃P:Fin n→Polynomial (BP 3),(∀i,P i≠0) ∧
      ∀ᶠ c in 𝓝 v,∃ᶠ b in 𝓝 c,∀ᶠ z in 𝓝 (center b),z 0≠0→∀i,
        height (P i) (z,w.s (unpack z) i)=0 ∧height (P i).derivative (z,w.s (unpack z) i)≠0:=by
  choose P nz zero simp using physical_simple_equation surf w onB v hy
  let g (i:Fin n) (z:Vec 3):=height (P i).derivative (z,w.s (unpack z) i)
  have hs:AnalyticAt ℂ (w.s ∘ unpack) (center v):=(unpack_center v ▸ w.hol _ hy).comp (unpack_an _)
  have an (i):AnalyticAt ℂ (g i) (center v):=by
    have hi:AnalyticAt ℂ (fun z=>w.s (unpack z) i) (center v):=((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin n=>ℂ) i).analyticAt _).comp hs
    exact (analytic_height (P i).derivative _).comp (f:=fun z=>(z,w.s (unpack z) i)) (analyticAt_id.prod hi)
  obtain near:=punctured_regular_centers v g an simp
  have roots:∀ᶠ z in 𝓝 (center v),∀i,height (P i) (z,w.s (unpack z) i)=0:=eventually_all.mpr zero
  have around:=centers_cont.continuousAt.tendsto.eventually roots.eventually_nhds
  refine ⟨P,nz,?_⟩
  filter_upwards [near,around.eventually_nhds] with c h a
  apply h.mp;filter_upwards [a] with b got h
  filter_upwards [h,got] with z dz rr nt i
  exact ⟨rr i,dz nt i⟩
end EAC.ResultI.Phase15
end
