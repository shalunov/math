module
public import ECCountAnalyticStrata16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count HP StrictCone Return14 Normal14
variable {d:ℕ}
def insertAt (i:Fin (d+1))(a:(Vec d) × ℂ):Vec (d+1):=i.insertNth a.2 a.1
theorem insertAt_an (i:Fin (d+1))(a:(Vec d) × ℂ):AnalyticAt ℂ (insertAt i) a:=by
  apply analyticAt_pi_iff.mpr
  intro j;cases j using Fin.succAboveCases i with
  | x=>simpa only [insertAt,Fin.insertNth_apply_same] using (analyticAt_snd : AnalyticAt ℂ (Prod.snd : (Vec d) × ℂ→ℂ) a)
  | p k=>
    simp only [insertAt,Fin.insertNth_apply_succAbove]
    exact ((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin d=>ℂ) k).analyticAt _).comp analyticAt_fst
theorem continuous_split (i:Fin (d+1)):Continuous (fun z:Vec (d+1)=>(i.removeNth z,z i)) :=
  (continuous_pi fun k=>continuous_apply (i.succAbove k)).prodMk (continuous_apply i)

theorem regular_zero_patch (f:Vec (d+1)→ℂ)(x v:Vec (d+1))(an:AnalyticAt ℂ f x)(zero:f x=0)
    (nz:fderiv ℂ f x v≠0):
    ∃g:Vec d→Vec (d+1),∀ᶠz in 𝓝 x,f z=0→∃u:Vec d,AnalyticAt ℂ g u ∧g u=z:=by
  classical
  obtain ⟨i,ni⟩:∃i:Fin (d+1),fderiv ℂ f x (Pi.single i 1)≠0:=by
    by_contra! fail;apply nz
    rw [pi_eq_sum_univ' v,map_sum]
    simp [map_smul,fail]
  let a:=i.removeNth x
  have rep(z:Vec (d+1)):insertAt i (i.removeNth z,z i)=z:=Fin.insertNth_eq_iff.mpr ⟨rfl,rfl⟩
  let H:=f ∘ insertAt i
  have atx:insertAt i (a,x i)=x:=rep x
  have ha:AnalyticAt ℂ H (a,x i):=(show AnalyticAt ℂ f (insertAt i (a,x i)) by rw [atx];exact an).comp (insertAt_an _ _)
  have ins:HasDerivAt (fun t:ℂ=>insertAt i (a,t)) (Pi.single i (1:ℂ)) (x i):=by
    apply hasDerivAt_pi.mpr;intro j;cases j using Fin.succAboveCases i with
    | x=>simpa [insertAt] using hasDerivAt_id' (x i)
    | p k=>simpa [insertAt,Fin.succAbove_ne] using hasDerivAt_const (x i) (a k)
  have dH:HasDerivAt (fun t=>H (a,t)) (fderiv ℂ f x (Pi.single i 1)) (x i):=by
    have der:HasFDerivAt f (fderiv ℂ f x) (insertAt i (a,x i)):=by rw [atx];exact an.differentiableAt.hasFDerivAt
    exact der.comp_hasDerivAt (x i) ins
  obtain ⟨h,ah,hx,_,equ⟩:=analytic_simple_branch ha (show H (a,x i)=0 by change f (insertAt i (a,x i))=0;rw [atx,zero]) dH ni
  let g(u:Vec d):=insertAt i (u,h u)
  have ag:AnalyticAt ℂ g a:=(insertAt_an i (a,h a)).comp (f:=fun u:Vec d=>(u,h u)) (analyticAt_id.prod ah)
  have ct:= (continuous_split i).continuousAt (x:=x)
  refine ⟨g,?_⟩
  filter_upwards [ct.tendsto.eventually equ,ct.fst.tendsto.eventually ag.eventually_analyticAt] with z eq good
  intro fz
  have eq':h (i.removeNth z)=z i:=eq (by simpa only [H,Function.comp_apply,rep] using fz)
  exact ⟨_,good,by change insertAt i (_,h _)=z;rw [eq',rep]⟩

def analyticImages (p:ℕ) {D:ℕ} (s:Set (Vec D)):Prop:=
  ∃C:Set (Vec p→Vec D),C.Countable ∧∀z∈s,∃g∈C,∃u:Vec p,AnalyticAt ℂ g u ∧g u=z

theorem analyticImages_iUnion {p D:ℕ}{ι:Type} [Countable ι](s:ι→Set (Vec D))(h:∀j,analyticImages p (s j)):
    analyticImages p (⋃j,s j):=by
  choose C cnt all using h
  refine ⟨⋃j,C j,countable_iUnion cnt,?_⟩
  rintro z hz;obtain ⟨j,hz⟩:=mem_iUnion.mp hz;obtain ⟨g,mem,u,an,eq⟩:=all j z hz
  exact ⟨g,mem_iUnion.mpr ⟨_,mem⟩,u,an,eq⟩
theorem regular_zero_atlas (f:Vec (d+1)→ℂ)(v:Vec (d+1)):
    analyticImages d {x|AnalyticAt ℂ f x∧f x=0∧fderiv ℂ f x v≠0}:=by
  let S:Set (Vec (d+1)):={x|AnalyticAt ℂ f x∧f x=0∧fderiv ℂ f x v≠0}
  choose g good using fun x:S=>regular_zero_patch f x v x.property.1 x.property.2.1 x.property.2.2
  choose O sub op mem using fun x:S=>_root_.mem_nhds_iff.mp (good x)
  have cov:S⊆⋃x:S,O x:=fun z hz=>mem_iUnion.mpr ⟨⟨z,hz⟩,mem _⟩
  obtain ⟨T,cnt,ct⟩:=(HereditarilyLindelofSpace.isLindelof S).elim_countable_subcover O op cov
  refine ⟨g '' T,cnt.image _,?_⟩
  intro z hz;obtain ⟨x,xt,zx⟩:=mem_iUnion₂.mp (ct hz)
  exact ⟨g x,⟨_,xt,rfl⟩,sub x zx hz.2.1⟩

theorem analytic_zero_atlas (f:Vec (d+1)→ℂ):
    analyticImages d {x|AnalyticAt ℂ f x ∧f x=0∧¬(f=ᶠ[𝓝 x] fun _=>0)}:=by
  obtain ⟨v,go⟩:=countable_hypersurface_tests (d+1)
  let S(j:ℕ×ℕ):Set (Vec (d+1)):=let g:=directional (v j.1) f j.2;{x|AnalyticAt ℂ g x ∧g x=0∧fderiv ℂ g x (v j.1)≠0}
  obtain ⟨C,cnt,all⟩:=analyticImages_iUnion S (fun j=>regular_zero_atlas _ _)
  exact ⟨C,cnt,fun z hz=>by obtain ⟨j,k,hs⟩:=go _ _ hz.1 hz.2.1 hz.2.2;exact all _ (mem_iUnion.mpr ⟨(j,k),hs⟩)⟩
end EAC.ResultI.Phase15
end



