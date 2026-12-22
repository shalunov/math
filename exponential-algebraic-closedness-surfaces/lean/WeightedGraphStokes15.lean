module
public import WeightedTraceForms15
public import StrictChartStokes15
public import StrictBranchSelection14
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Measure
open scoped Classical
namespace EAC.ResultI.Weighted15
variable {e n m:ℕ} {S:Set (Vec n)} {π:Vec n→Vec e} {u:Vec e}

theorem trace_zero_on_empty_support (ω:RealForm n m) (zero:∀x∈S,π x=u→ω x=0):
    frameTrace S π (branchForm ω) u=0:=by
  classical
  by_cases h:Nonempty (FiberFrame S π u)
  · let F:=Classical.choice h
    rw [frameTrace_eq _ (branchForm_local _) F]
    apply Finset.sum_eq_zero;intro i _
    have hit:F.g i u∈S∩π ⁻¹' {u}:=F.good.self_of_nhds.2.2 ▸ mem_range_self i
    rw [branchForm,zero _ hit.1 hit.2];exact map_zero (ContinuousAlternatingMap.compContinuousLinearMapCLM _)
  · simp [frameTrace,h]

theorem integral_d_zero (α:RealForm e m) (sm:ContDiff ℝ 1 α) (comp:HasCompactSupport α) (v:Fin (m+1)→Vec e):
    (∫x,extDeriv α x v)=0:=by
  let g (i:Fin (m+1)) (x:Vec e):=α x (i.removeNth v)
  have gc (i):HasCompactSupport (g i):=comp.comp_left (g:=fun (A : Vec e [⋀^Fin m]→L[ℝ] ℂ) => A (i.removeNth v)) (show (0:Vec e [⋀^Fin m]→L[ℝ] ℂ) (i.removeNth v)=0 from rfl)
  have gs (i):ContDiff ℝ 1 (g i):=(ContinuousAlternatingMap.apply ℝ _ ℂ (i.removeNth v)).contDiff.comp sm
  have df (i):Integrable (fun x=>fderiv ℝ (g i) x (v i)) volume:=
    (((gs i).continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport ((gc i).fderiv_apply (𝕜:=ℝ) (v i))
  have no (i):(∫x,fderiv ℝ (g i) x (v i))=0:=by
    have h:=StrictCone.compact_test_parts (μ:=volume) (g i) (fun _=>1) (v i) (gc i) (gs i) contDiff_const
    simpa using h.symm
  have eq (x):extDeriv α x v=∑ i:Fin (m+1),(-1:ℂ)^i.val * fderiv ℝ (g i) x (v i):=by
    rw [extDeriv_apply (sm.differentiable one_ne_zero x)]
    apply Finset.sum_congr rfl;intro i _;simp [g,smul_eq_mul]
  simp_rw [eq]
  rw [integral_finsetSum _ (fun i _=>(df i).const_mul _)]
  simp_rw [integral_const_mul,no];simp

/-- On any compact support avoiding the ramification/branch cut, genuine
Stokes on the entire affine graph is just Euclidean Stokes on its canonical
finite-sheet trace. No partition boundaries or multiplicity factors. -/
theorem supported_graph_stokes (S:Set (Vec n)) (closed:IsClosed S) (π:Vec n→Vec e) (cp:Continuous π)
    (ω:RealForm n m) (sm:ContDiff ℝ 1 ω) (comp:HasCompactSupport ω)
    (atlas:∀x∈S,x∈tsupport ω→Nonempty (FiberFrame S π (π x))) (v:Fin (m+1)→Vec e):
    (∫u,frameTrace S π (branchForm (extDeriv ω)) u v)=0:=by
  let K:=π '' (tsupport ω ∩ S)
  have kc:IsCompact K:=(comp.inter_right closed).image cp
  let β:=frameTrace S π (branchForm ω)
  have z (u:Vec e) (out:u∉K):β u=0:=trace_zero_on_empty_support _ (fun x xs eq=>image_eq_zero_of_notMem_tsupport (fun mem=>out ⟨x,⟨mem,xs⟩,eq⟩))
  have nz (u:Vec e) (out:u∉K):β=ᶠ[𝓝 u] (fun _=>0):=(show ∀ᶠ y in 𝓝 u,y∉K from kc.isClosed.isOpen_compl.mem_nhds out).mono fun x hx=>z x hx
  have reg:ContDiff ℝ 1 β:=contDiff_iff_contDiffAt.mpr fun u=>by
    by_cases h:u∈K
    · obtain ⟨x,⟨hx,xs⟩,rfl⟩:=h
      exact trace_contDiff ω sm (Classical.choice (atlas x xs hx))
    · exact contDiffAt_const.congr_of_eventuallyEq (nz u h)
  have id (u:Vec e):extDeriv β u=frameTrace S π (branchForm (extDeriv ω)) u:=by
    by_cases h:u∈K
    · obtain ⟨x,⟨hx,xs⟩,rfl⟩:=h
      exact trace_d ω sm (Classical.choice (atlas x xs hx))
    · rw [(nz u h).extDeriv_eq,trace_zero_on_empty_support]
      · simp [extDeriv];exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n:=m) ℝ (Vec e) ℂ)
      · intro x xs eq
        have off:x∉tsupport ω:=fun hx=>h ⟨x,⟨hx,xs⟩,eq⟩
        simp only [extDeriv,fderiv_of_notMem_tsupport ℝ off];exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n:=m) ℝ (Vec n) ℂ)
  simpa only [←id] using integral_d_zero β reg (HasCompactSupport.intro kc z) v
end EAC.ResultI.Weighted15
end
