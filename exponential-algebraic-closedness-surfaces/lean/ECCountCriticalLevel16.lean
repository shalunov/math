module
public import ECCountTrueLevelAtlas16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count HP StrictCone Return14 Normal14
variable {d:ℕ}

theorem countable_regular_levels (f:Vec (d+1)→ℂ):∃C:Set (Vec d→Vec (d+1)),C.Countable ∧
    ∀z:Vec (d+1),AnalyticAt ℂ f z→f z=0→fderiv ℂ f z≠0→
    ∃h∈C,∃u:Vec d,AnalyticAt ℂ h u ∧h u=z ∧ (fderiv ℂ h u).toLinearMap.range=(fderiv ℂ f z).toLinearMap.ker:=by
  classical
  let S:Set (Vec (d+1)):={z|AnalyticAt ℂ f z ∧f z=0∧fderiv ℂ f z≠0}
  have nz (x:S):∃v,fderiv ℂ f x.val v≠0:=by by_contra! no;apply x.property.2.2;ext v;exact no _
  choose v use using nz
  choose g run using fun x:S=>regular_level_patch f x.val (v x) x.property.1 x.property.2.1 (use x)
  choose O sub op mem using fun x:S=>_root_.mem_nhds_iff.mp (run x)
  have cov:S⊆⋃x:S,O x:=fun z hz=>mem_iUnion.mpr ⟨⟨z,hz⟩,mem _⟩
  obtain ⟨T,cnt,c⟩:=(HereditarilyLindelofSpace.isLindelof S).elim_countable_subcover O op cov
  refine ⟨g '' T,cnt.image _,fun z an zero nz=>?_⟩
  obtain ⟨x,xt,xz⟩:=mem_iUnion₂.mp (c ⟨an,zero,nz⟩)
  exact ⟨g x,⟨_,xt,rfl⟩,sub x xz zero⟩

theorem critical_zero_atlas (f:Vec (d+1)→ℂ):
    analyticImages d {x|AnalyticAt ℂ f x ∧fderiv ℂ f x=0 ∧¬(f=ᶠ[𝓝 x] fun _=>f x)}:=by
  let A (i:Fin (d+1)) (z:Vec (d+1)):=fderiv ℂ f z (Pi.single i 1)
  let S (i:Fin (d+1)):Set (Vec (d+1)):={x|AnalyticAt ℂ (A i) x ∧A i x=0 ∧¬(A i=ᶠ[𝓝 x] fun _=>0)}
  obtain ⟨C,cnt,all⟩:=analyticImages_iUnion S (fun i=>analytic_zero_atlas (A i))
  refine ⟨C,cnt,fun z ⟨af,nul,live⟩=>all z (mem_iUnion.mpr ?_)⟩
  by_contra! none
  have each(i):A i=ᶠ[𝓝 z] fun _=>0:=by
    by_contra h
    apply none i
    exact ⟨show AnalyticAt ℂ (directional (Pi.single i 1) f 1) z from dir_analytic af _ _,by simp [A,nul],h⟩
  obtain ⟨r,rp,all⟩:=Metric.mem_nhds_iff.mp (af.eventually_analyticAt.and (Filter.eventually_all.mpr each))
  have zr:z∈ball z r:=mem_ball_self rp
  have eq:Set.EqOn f (fun _=>f z) (ball z r):=isOpen_ball.eqOn_of_fderiv_eq
    (convex_ball z r).isPreconnected (fun x h=>(all h).1.differentiableAt.differentiableWithinAt) (differentiableOn_const _)
    (fun x hx=>by
      change fderiv ℂ f x=fderiv ℂ (Function.const _ (f z)) x
      rw [fderiv_const];ext v
      rw [pi_eq_sum_univ' v,map_sum]
      simp only [map_smul]
      change (∑i,v i • A i x)=0; simp [(all hx).2]) zr rfl
  exact live (Filter.mem_of_superset (ball_mem_nhds z rp) (fun x hx=>eq hx))

theorem tail_loses_rank (f:Vec (d+1)→Vec (d+1))(g:Vec d→Vec (d+1))(u:Vec d)
    (ag:AnalyticAt ℂ g u)(af:AnalyticAt ℂ f (g u))
    (level:(fderiv ℂ g u).toLinearMap.range=(fderiv ℂ (fun x=>f x 0) (g u)).toLinearMap.ker)
    (fail:¬Function.Injective (fderiv ℂ f (g u))):
    ¬Function.Injective (fderiv ℂ (fun v=>Fin.tail (f (g v))) u):=by
  classical
  intro inj;apply fail
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff];intro v hv
  have zero:fderiv ℂ f (g u) v=0:=hv
  have first: fderiv ℂ (fun x=>f x 0) (g u) v=0:=by
    have hv:=((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin (d+1)=>ℂ) 0).hasFDerivAt.comp (g u) af.differentiableAt.hasFDerivAt).fderiv
    change fderiv ℂ ((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin (d+1)=>ℂ) 0)∘f) (g u) v=0
    rw [hv];simp [zero]
  obtain ⟨a,ha⟩:=show v∈(fderiv ℂ g u).toLinearMap.range by rw [level];exact first
  change fderiv ℂ g u a=v at ha
  let tail:Vec (d+1)→L[ℂ] Vec d:=ContinuousLinearMap.pi (fun i=>ContinuousLinearMap.proj i.succ)
  have eq: fderiv ℂ (fun v=>Fin.tail (f (g v))) u=tail.comp ((fderiv ℂ f (g u)).comp (fderiv ℂ g u)):=
    (tail.hasFDerivAt.comp u (af.differentiableAt.hasFDerivAt.comp u ag.differentiableAt.hasFDerivAt)).fderiv
  have az:a=0:=inj (by rw [map_zero,eq];change tail (fderiv ℂ f (g u) (fderiv ℂ g u a))=0;rw [ha,zero,map_zero])
  simpa [az] using ha.symm
end EAC.ResultI.Phase15
end

