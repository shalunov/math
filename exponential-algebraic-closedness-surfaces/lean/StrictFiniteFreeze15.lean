module
public import StrictImaginaryUniqueness15
public import StrictStrippedOverlap15
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.StrictCone.Freeze15
variable {d:ℕ} {J:Type} [Fintype J]

theorem germ_domain (f g:Vec d→ℂ) (x:Vec d) (af:AnalyticAt ℂ f x) (ag:AnalyticAt ℂ g x)
    (hf:¬f=ᶠ[𝓝 x] (fun _=>0)) (hg:¬g=ᶠ[𝓝 x] (fun _=>0)) :
    ¬(fun y=>f y*g y)=ᶠ[𝓝 x] (fun _=>0) := by
  intro z
  obtain ⟨r,rp,h⟩:=Metric.mem_nhds_iff.mp ((af.eventually_analyticAt.and ag.eventually_analyticAt).and z)
  have fr:∃ᶠ y in 𝓝 x,f y≠0:=by intro no;apply hf;filter_upwards [no] with y hy;exact not_not.mp hy
  obtain ⟨p,np,pr⟩:=(fr.and_eventually (ball_mem_nhds x rp)).exists
  have wp : g=ᶠ[𝓝 p] (fun _=>0) := by
    filter_upwards [isOpen_ball.mem_nhds pr,(h pr).1.1.continuousAt.eventually_ne np] with y hy ny
    exact (mul_eq_zero.mp (h hy).2).resolve_left ny
  have an:AnalyticOnNhd ℂ g (ball x r):=fun _ hy=>(h hy).1.2
  apply hg
  filter_upwards [ball_mem_nhds x rp] with y hy
  exact an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball x r).isPreconnected pr wp hy

theorem finite_avoidance (v:Fin d→ℝ) (f:J→Vec d→ℂ) (an:∀j,AnalyticAt ℂ (f j) (imagCenter v))
    (nz:∀j,¬f j=ᶠ[𝓝 (imagCenter v)] (fun _=>0)) :
    ∃ᶠ b in 𝓝 v,∀j,f j (imagCenter b)≠0 := by
  classical
  let x:=imagCenter v
  have prod (S:Finset J):¬(fun y=>∏j∈S,f j y)=ᶠ[𝓝 x] (fun _=>0) := by
    induction S using Finset.induction with
    | empty=>intro he;simpa using he.eq_of_nhds
    | insert j S out IH=>
      simpa [Finset.prod_insert,out] using germ_domain (f j) (fun y=>∏j∈S,f j y) x (an j)
        (Finset.analyticAt_fun_prod S (fun l _=>an l)) (nz j) IH
  intro bad
  apply prod Finset.univ
  apply imaginary_germ v (Finset.analyticAt_fun_prod Finset.univ (fun l _=>an l))
  filter_upwards [bad] with y hy
  by_contra pos;exact hy (fun j=>Finset.prod_ne_zero_iff.mp pos j (Finset.mem_univ _))

def center (v:Fin d→ℝ) : Vec (d+1) := boundaryInclusion d (imagCenter v)
theorem centers_cont : Continuous (center (d:=d)) := (boundaryInclusion d).continuous.comp (continuous_pi fun i=>by unfold imagCenter imagScalar;fun_prop)

theorem vertical_trace_nonzero (g:Vec (d+1)→ℂ) (v:Fin d→ℝ)
    (non:¬(∀ᶠ z in 𝓝 (center v), z 0=0→g z=0)) :
    ¬(g ∘ boundaryInclusion d)=ᶠ[𝓝 (imagCenter v)] (fun _=>0) := by
  intro van;apply non
  have c:Continuous (tailVec (d:=d)) := continuous_pi fun j=>continuous_apply j.succ
  have tg:Tendsto tailVec (𝓝 (center v)) (𝓝 (imagCenter v)) := by simpa [center] using (c.continuousAt (x:=center v)).tendsto
  filter_upwards [tg.eventually van] with z hz h0
  have eq:boundaryInclusion d (tailVec z)=z:=by ext i;cases i using Fin.cases with
    | zero=>simpa using h0.symm
    | succ k=>rfl
  exact eq ▸ hz

/-- For a finite family of true joint nonzero holomorphic germs there
is ONE list of integer orders, chosen before the imaginary center,
and there are simultaneous good centers in every smaller real box.
Each remaining unit is JOINTLY holomorphic, so complex perturbations
of all variables, including the center, are allowed. -/
theorem simultaneous_orders (v:Fin d→ℝ) (f:J→Vec (d+1)→ℂ)
    (an:∀j,AnalyticAt ℂ (f j) (center v)) (nz:∀j,¬f j=ᶠ[𝓝 (center v)] (fun _=>0)) :
    ∃k:J→ℕ,∃u:J→Vec (d+1)→ℂ,
    (∀j,AnalyticAt ℂ (u j) (center v) ∧ ∀ᶠ z in 𝓝 (center v), f j z=z 0^(k j)*u j z) ∧
    ∃ᶠ b in 𝓝 v,∀j,AnalyticAt ℂ (u j) (center b) ∧ u j (center b)≠0 ∧
      ∀ᶠ z in 𝓝 (center b), f j z=z 0^(k j)*u j z := by
  choose k u au fac trace using fun j=>maximal_axis_factor (f j) (center v) 0 (by simp [center]) (an j) (nz j)
  refine ⟨k,u,fun j=>⟨au j,fac j⟩,?_⟩
  have ne:=finite_avoidance v (fun j=>u j ∘ boundaryInclusion d)
    (fun j=>(show AnalyticAt ℂ (u j) (boundaryInclusion d (imagCenter v)) from au j).comp ((boundaryInclusion d).analyticAt _)) (fun j=>vertical_trace_nonzero (u j) v (trace j))
  have t:=centers_cont (d:=d) |>.continuousAt (x:=v)
  apply ne.mp
  filter_upwards [eventually_all.mpr (fun j=>t.eventually ((au j).eventually_analyticAt.and (fac j).eventually_nhds))]
    with b hb non j
  exact ⟨(hb j).1,non j,(hb j).2⟩

end EAC.ResultI.StrictCone.Freeze15
end
