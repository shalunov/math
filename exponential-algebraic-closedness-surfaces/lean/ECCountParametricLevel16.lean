module
public import ECCountQuotientGerm16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Matrix Module
namespace EAC.ResultI.Phase15
open Count.HP StrictCone Return14 Toric16 Toric16.General16 Toric16.FiniteAtlas Normal14

theorem parameter_open {E F:Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] [CompleteSpace F]
    (H:E×F→F) (a:E) (t:F) (an:AnalyticAt ℂ H (a,t))
    (rank:Function.Injective (fderiv ℂ (fun z=>H (a,z)) t)) (S:Set F)(near:S∈𝓝 t):
    ∃U∈𝓝 a,∃V∈𝓝 (H (a,t)),∀b∈U,∀w∈V,∃z∈S,H (b,z)=w:=by
  let f:E×F→E×F:=fun w=>(w.1,H w)
  let L:=fderiv ℂ H (a,t)
  have hL:HasFDerivAt H L (a,t):=an.differentiableAt.hasFDerivAt
  have emb:HasFDerivAt (fun z:F=>(a,z)) ((0:F→L[ℂ]E).prod (ContinuousLinearMap.id ℂ F)) t:=
    (hasFDerivAt_const (𝕜:=ℂ) a t).prodMk (hasFDerivAt_id t)
  have eq:fderiv ℂ (fun z=>H (a,z)) t=L.comp ((0:F→L[ℂ]E).prod (ContinuousLinearMap.id ℂ F)):= (hL.comp t emb).fderiv
  have inj:Function.Injective (fderiv ℂ f (a,t)):=by
    have hd:=((ContinuousLinearMap.fst ℂ E F).hasFDerivAt (x:=(a,t))).prodMk hL
    rw [show fderiv ℂ f (a,t)=_ from hd.fderiv]
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨x,y⟩ h
    change (x,L (x,y))=(0,0) at h
    obtain ⟨rfl,h⟩:=Prod.mk.inj h
    have y0:y=0:=by
      apply (injective_iff_map_eq_zero _).mp rank
      rw [eq];simpa using h
    rw [y0];rfl
  obtain ⟨g,ag,left,right⟩:=analytic_inverse_germ (f:=f) (analyticAt_fst.prod an) inj
  have c:g (f (a,t))=(a,t):=left.self_of_nhds
  have ns:∀ᶠw in 𝓝 (f (a,t)),(g w).2∈S:=(show Tendsto (fun w=>(g w).2) _ (𝓝 t) by simpa only [Function.comp_def,c] using (continuous_snd.continuousAt.comp ag.continuousAt).tendsto).eventually near
  have both:(fun z:E×F=> (g z).2∈S ∧ f (g z)=z) ⁻¹' {True}∈𝓝 (a,H (a,t)):=by
    filter_upwards [ns,right] with w hwn hwr;simp [hwn,hwr]
  obtain ⟨U,un,V,vn,sub⟩:=mem_nhds_prod_iff.mp both
  refine ⟨U,un,V,vn,fun b hb w hw=>?_⟩
  have h:(g (b,w)).2∈S ∧ f (g (b,w))=(b,w):=by simpa using sub (mk_mem_prod hb hw)
  have e:(g (b,w)).1=b:=congrArg Prod.fst h.2
  have cast:(b,(g (b,w)).2)=g (b,w):=Prod.ext e.symm rfl
  exact ⟨_,h.1,(congrArg H cast).trans (congrArg Prod.snd h.2)⟩
end EAC.ResultI.Phase15
end
