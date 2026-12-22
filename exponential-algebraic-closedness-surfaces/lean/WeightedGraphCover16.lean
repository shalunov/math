module
public import WeightedLocalDistinctSheets16
public import Mathlib.Topology.Homotopy.Lifting
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
abbrev GraphSpace {X:Type*}(S:X→Finset ℂ):={p:X × ℂ // p.2∈S p.1}
def graphProj {X:Type*}(S:X→Finset ℂ)(z:GraphSpace S):X:=z.val.1
theorem graph_even {X:Type*}[TopologicalSpace X](S:X→Finset ℂ){x:X}{U:Set X}
    (op:IsOpen U)(hx:x∈U){I:Type*}[Fintype I][TopologicalSpace I][DiscreteTopology I]
    (s:I→X→ℂ)(ct:∀i,ContinuousOn (s i) U)(inj:∀w∈U,Function.Injective (fun i=>s i w))
    (allx:∀w∈U,∀z,z∈S w ↔ ∃ i,s i w=z):IsEvenlyCovered (graphProj S) x I:=by
  let E:=GraphSpace S
  let K:=(graphProj S) ⁻¹' U
  have point(p:K):∃i,s i (graphProj S p.val)=p.val.val.2:=(allx _ p.2 _).mp p.val.2
  choose lab eq using point
  let x0:=fun p:K=>graphProj S p.val
  let z0:=fun p:K=>p.val.val.2
  have xc:Continuous x0:=continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
  have zc:Continuous z0:=continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
  have sel(i):Continuous (fun p:K=>s i (x0 p)):=(ct i).comp_continuous xc (fun p=>p.2)
  have lc:Continuous lab:=by
    apply continuous_iff_continuousAt.mpr;intro p
    have sep(i)(ni:i≠lab p):∀ᶠq in 𝓝 p,s i (x0 q)≠z0 q:=by
      have v:s i (x0 p)≠z0 p:=fun e=>ni (inj _ p.2 (e.trans (eq p).symm))
      exact (((sel i).continuousAt.sub zc.continuousAt).eventually_ne (sub_ne_zero.mpr v)).mono (fun q h e=>h (sub_eq_zero.mpr e))
    have all:∀ᶠq in 𝓝 p,∀i: I,i≠lab p→s i (x0 q)≠z0 q:=eventually_all.mpr (fun i=>by by_cases n:i=lab p;exact .of_forall (fun _ ne=>(ne n).elim);exact (sep i n).mono (fun _ ne _=>ne))
    apply continuousAt_const.congr_of_eventuallyEq
    exact all.mono fun q guard=>by by_contra ne;exact guard (lab q) ne (eq q)
  let f:=fun p:K=>((⟨x0 p,p.2⟩:U),lab p)
  let g:=fun p:U × I=>(⟨(⟨(p.1.val,s p.2 p.1.val),(allx p.1.val p.1.2 _).mpr ⟨p.2,rfl⟩⟩:E),p.1.2⟩:K)
  have fg(p:U × I):f (g p)=p:=by
    apply Prod.ext (by rfl)
    exact inj _ p.1.2 (eq (g p))
  have gf(p:K):g (f p)=p:=by
    apply Subtype.ext;apply Subtype.ext;apply Prod.ext (by rfl);exact eq p
  have cf:Continuous f:=(xc.subtype_mk _).prodMk lc
  have cs:Continuous (fun p:U × I=>s p.2 p.1.val):=by
    apply continuous_iff_continuousAt.mpr;intro p
    have loc:∀ᶠq:U × I in 𝓝 p,q.2=p.2:=continuousAt_snd.tendsto.eventually (isOpen_discrete ({p.2}:Set I) |>.mem_nhds rfl)
    apply ((ct p.2).restrict.continuousAt.comp continuousAt_fst).congr_of_eventuallyEq
    exact loc.mono (fun q eq=>by change s q.2 q.1.val=s p.2 q.1.val;rw [eq])
  have cg:Continuous g:=((continuous_subtype_val.comp continuous_fst).prodMk cs).subtype_mk _ |>.subtype_mk _
  exact ⟨inferInstance,U,hx,op,op.preimage (continuous_fst.comp continuous_subtype_val),⟨⟨f,g,gf,fg⟩,cf,cg⟩,fun _=>rfl⟩
end EAC.ResultI.Weighted15.Divisor16
end
