module
public import ECCountValuedDisplacement16
public import StrictRealFrozen15
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module
open scoped Classical
namespace EAC.ResultI.Phase15
open Count.HP StrictCone Return14 Freeze15 Tropical
variable {a n d k:ℕ} {B:Set (Vec a)}
theorem real_clock (v:Space k):
    Tendsto (fun t:ℝ=>Fin.cons ((t:ℂ)⁻¹) (imagCenter v)) atTop (𝓝 (Freeze15.center v)):=by
  apply tendsto_pi_nhds.mpr;intro i
  refine Fin.cases ?_ (fun j=>?_) i
  · change Tendsto (fun t:ℝ=>(t:ℂ)⁻¹) atTop (𝓝 ((Freeze15.center v) 0))
    simpa [Freeze15.center,boundaryInclusion_head,←Complex.ofReal_inv,Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_inv_atTop_zero
  simp [Freeze15.center]

theorem concrete_chow_control (D:ChowData B n) (inj:Function.Injective D.w) (h:CoordRing B)
    (Y:Set (Vec (a+n))) (valid:∀ω:CoordRing B→ₐ[ℂ]ℂ,ω h≠0→D.valid Y ω)
    (τ:Vec (k+1)→CoordRing B→ₐ[ℂ]ℂ) (v:Space k)
    (o:Fin D.m→ℤ) (u:Fin D.m→Vec (k+1)→ℂ)
    (repr:CoefficientsOn τ D.A D.Q h (Freeze15.center v) o u)
    (live:∃j,D.A j≠0) (geom:n=d+2) (dim:D.d≤d) (N:Space n→L[ℝ]Space d):
    let c:=fun i=>if D.A i=0 then 0 else u i (Freeze15.center v)
    IsClosed (valuedSupport D.w c (fun i=>(o i:ℝ))) ∧ ∃C:ℝ,0<C ∧ controlled N C (visibleLocus (valuedSupport D.w c (fun i=>(o i:ℝ))) N):=by
  subst n
  let p:ℝ→Vec (k+1):=fun t:ℝ=>Fin.cons ((t:ℂ)⁻¹) (imagCenter v)
  let G:=fun _:ℝ=>(0:Space ((d+2)+1))
  have curve:unaryCurve G:=by intro j α U x t y _ _ hy;exact Uniform.eq (Uniform.c 0) hy
  obtain ⟨i,nz,s,_,atS⟩:=real_frozen D h τ (Freeze15.center v) repr live p (real_clock v) (.of_forall fun _=>rfl) G curve
  let F:FrozenBank B (d+2) τ (Freeze15.center v) p (realShift G):=⟨D,h,o,u,repr,i,nz,s,atS⟩
  have non:F.residue≠0:=fun ee=>(F.residue_ne i).mpr nz (congrFun ee i)
  obtain ⟨K,poly⟩:=F.valued_polyhedra inj Y valid (real_clock v) (.of_forall fun _=>rfl)
  refine ⟨?_,?_⟩
  · change IsClosed (valuedSupport F.data.w F.residue (fun j=>(F.order j:ℝ)))
    rw [poly];apply isClosed_biUnion_finset;intro j _;exact weak_closed ..
  exact valued_displacement inj F.residue non (fun j=>(o j:ℝ)) dim N (fun w=>F.all_initials inj Y valid (real_clock v) (.of_forall fun _=>rfl) w)
end EAC.ResultI.Phase15
end

