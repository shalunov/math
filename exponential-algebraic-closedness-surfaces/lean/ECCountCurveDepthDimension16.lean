module
public import ECCountPriorDiscFrontier16
public import ECCountPriorBoundaryNet16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical
namespace EAC.ResultI.Weighted15.BoundaryNet
open Divisor16 EAC.ResultI.Count EAC.ResultI.Count.HP
variable {F G:ℂ × ℂ→ℂ}{S:Set (ℂ × ℂ)}{h:ℝ}
theorem frontier_projection_null (zero:∀x∈S,x∈depthBoundary F G h)
    (af:∀x∈S,AnalyticAt ℂ F x ∧ ¬F=ᶠ[𝓝 x] 0)(ag:∀x∈S,AnalyticAt ℂ G x)
    (π:ℂ × ℂ→ℂ)(dp:∀x∈S,DifferentiableAt ℝ π x): volume (π '' S)=0:=by
  classical
  have loc:∀x∈S,∃U∈𝓝[S] x,volume (π '' U)=0:=by
    intro x hx
    obtain ⟨v,vn,vert⟩:=transverse_line (af x hx).1 (zero x hx).1 (af x hx).2
    let E:=framedHomeo x v vn
    have pivot:E (0,0)=x:=by change lineFrame x v (0,0)=x;simp [lineFrame]
    have aE(u):AnalyticAt ℂ E u:=lineFrame_analytic x v u
    let F':=F∘E
    have an:AnalyticAt ℂ F' (0,0):=(pivot ▸ (af x hx).1).comp (aE _)
    have z:F' (0,0)=0:=by change F (E (0,0))=0;rw [pivot];exact (zero x hx).1
    have non:¬(fun w:ℂ=>F' (0,w))=ᶠ[𝓝 0] (fun _=>0):=by
      change ¬(fun w:ℂ=>F (lineFrame x v (0,w)))=ᶠ[𝓝 0] 0
      simpa only [lineFrame,zero_smul,add_zero] using vert
    obtain ⟨A⟩:=original_disc_atlas an z non
    have nz:=((an.comp (analyticAt_const.prod analyticAt_id)).eventually_eq_zero_or_eventually_ne_zero).resolve_left non
    have sing:∀ᶠw in 𝓝 (0:ℂ),F' (0,w)=0→w=0:=by
      filter_upwards [eventually_nhdsWithin_iff.mp nz] with w hw zw;by_contra ne;exact (hw ne) zw
    have transfer(u)(hu:u∈E ⁻¹' S):u∈depthBoundary F' (G∘E) h:=by
      have oz:=zero (E u) hu
      refine ⟨oz.1,oz.2.1,?_⟩
      have freq:=oz.2.2
      rw [←E.map_nhds_eq u] at freq;exact freq
    obtain ⟨W,wn,null⟩:=local_atlas_null A (p:=π∘E) transfer
      (fun u hu=>(ag _ hu).comp (aE _))
      (fun u hu=>(dp _ hu).comp u ((aE _).differentiableAt.restrictScalars ℝ)) sing
    refine ⟨E '' W∩S,inter_mem (mem_nhdsWithin_of_mem_nhds ?_) self_mem_nhdsWithin,measure_mono_null ?_ null⟩
    · rw [←pivot,←E.map_nhds_eq (0,0)];exact image_mem_map wn
    · rintro _ ⟨_,⟨⟨u,hu,rfl⟩,um⟩,rfl⟩;exact ⟨u,⟨hu,um⟩,rfl⟩
  choose! U un nul using loc
  obtain ⟨T,sub,ct,cov⟩:=TopologicalSpace.countable_cover_nhdsWithin un
  apply measure_mono_null _ ((measure_biUnion_null_iff ct).mpr (fun x hx=>nul x (sub hx)))
  rintro _ ⟨x,hx,rfl⟩;obtain ⟨y,hy,hU⟩:=mem_iUnion₂.mp (cov hx)
  exact mem_iUnion₂.mpr ⟨y,hy,mem_image_of_mem _ hU⟩

def readPair (v:Space 2):ℂ:=⟨v 0,v 1⟩
def unpair (z:ℂ):Space 2:=![z.re,z.im]
theorem readPair_open: IsOpenMap readPair:=by
  have c:Continuous unpair:=by apply continuous_pi;intro i;fin_cases i <;> simp [unpair] <;> fun_prop
  intro U op
  have eq:readPair '' U=unpair ⁻¹' U:=by
    ext z;constructor
    · rintro ⟨v,h,rfl⟩;have e:unpair (readPair v)=v:=by funext i;fin_cases i <;> rfl
      exact e.symm ▸ h
    · intro hz;exact ⟨unpair z,hz,rfl⟩
  rw [eq];exact op.preimage c
theorem frontier_dim {n:ℕ}(f:ℂ × ℂ→Space n)
    (zero:∀x∈S,x∈depthBoundary F G h)(af:∀x∈S,AnalyticAt ℂ F x ∧ ¬F=ᶠ[𝓝 x] 0)
    (ag:∀x∈S,AnalyticAt ℂ G x)(df:∀x∈S,DifferentiableAt ℝ f x):DimLE 1 (f '' S):=by
  intro i
  let g:=fun u:ℂ × ℂ=>fun j:Fin 2=>f u (i j)
  have dg(u)(hu:u∈S):DifferentiableAt ℝ (readPair∘g) u:=by
    have e:(readPair∘g)=(fun x=>(f x (i 0):ℂ)+(f x (i 1):ℂ)*Complex.I):=by
      funext x;apply Complex.ext <;> simp [readPair,g]
    rw [e]
    have h0: DifferentiableAt ℝ (fun x=>f x (i 0)) u:=differentiableAt_pi.mp (df u hu) _
    have h1: DifferentiableAt ℝ (fun x=>f x (i 1)) u:=differentiableAt_pi.mp (df u hu) _
    fun_prop
  have no:=MeasureTheory.Measure.interior_eq_empty_of_null (frontier_projection_null zero af ag (readPair∘g) dg)
  rw [image_image];change interior (g '' S)=∅
  apply Set.eq_empty_iff_forall_notMem.mpr;intro v hv
  have inc:readPair '' interior (g '' S) ⊆ (readPair∘g) '' S:=by
    rintro _ ⟨v,hv,rfl⟩;obtain ⟨x,hx,rfl⟩:=interior_subset hv;exact ⟨x,hx,rfl⟩
  have vv:=interior_maximal inc (readPair_open _ isOpen_interior) (mem_image_of_mem readPair hv)
  simp only [no,mem_empty_iff_false] at vv
end EAC.ResultI.Weighted15.BoundaryNet
end
