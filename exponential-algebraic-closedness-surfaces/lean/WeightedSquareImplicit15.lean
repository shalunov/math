module
public import WeightedPolynomialJacobian15
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Weighted15

theorem analytic_square_implicit {E F:Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] [CompleteSpace F] {G:E×F→F} {a:E} {b:F}
    (an:AnalyticAt ℂ G (a,b)) (zero:G (a,b)=0)
    (hi:Function.Injective (fderiv ℂ (fun z=>G (a,z)) b)) :
    ∃g:E→F,AnalyticAt ℂ g a ∧ g a=b ∧ (∀ᶠ u in 𝓝 a, G (u,g u)=0) ∧
      ∀ᶠ w in 𝓝 (a,b), G w=0 → g w.1=w.2 := by
  let T:E×F→E×F:=fun u=>(u.1,G u)
  have anT:AnalyticAt ℂ T (a,b):=analyticAt_fst.prod an
  let L:=fderiv ℂ G (a,b)
  have hL:HasFDerivAt G L (a,b):=an.differentiableAt.hasFDerivAt
  have vert:∀x:F,L (0,x)=fderiv ℂ (fun z=>G (a,z)) b x:=by
    have sl:HasFDerivAt (fun z:F=>(a,z)) ((0:F→L[ℂ]E).prod (ContinuousLinearMap.id ℂ F)) b:=
      (hasFDerivAt_const a b).prodMk (hasFDerivAt_id b)
    intro x
    exact (congrArg (fun (q:F→L[ℂ]F)=>q x) (hL.comp b sl).fderiv).symm
  have inj:Function.Injective (fderiv ℂ T (a,b)):=by
    rw [show fderiv ℂ T (a,b)=_ from
      ((ContinuousLinearMap.fst ℂ E F).hasFDerivAt.prodMk hL).fderiv]
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨u,v⟩ h
    change (u,L (u,v))=(0,0) at h
    obtain ⟨rfl,h⟩:=Prod.mk.inj h
    rw [vert] at h
    exact Prod.ext rfl (hi (h.trans (map_zero _).symm))
  obtain ⟨r,ar,left,right⟩:=StrictCone.analytic_inverse_germ anT inj
  have ee:T (a,b)=(a,0):=Prod.ext rfl zero
  rw [ee] at ar right
  have atb:=left.self_of_nhds
  rw [ee] at atb
  have sec:AnalyticAt ℂ (fun u:E=>(u,(0:F))) a:=analyticAt_id.prod analyticAt_const
  have az:AnalyticAt ℂ (fun u=>r (u,0)) a:=ar.comp (f:=fun u=>(u,0)) sec
  refine ⟨fun u=>(r (u,0)).2,analyticAt_snd.comp (f:=fun u=>r (u,0)) az,
    congrArg Prod.snd atb,?_,?_⟩
  · filter_upwards [sec.continuousAt.eventually right] with u hu
    have h1:(r (u,0)).1=u:=congrArg Prod.fst hu
    exact (congrArg G (show (u,(r (u,0)).2)=r (u,0) from Prod.ext h1.symm rfl)).trans (congrArg Prod.snd hu)
  filter_upwards [left] with w hw zw
  rw [show T w=(w.1,0) from Prod.ext rfl zw] at hw
  exact congrArg Prod.snd hw
end EAC.ResultI.Weighted15
end
