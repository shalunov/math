module
public import ECCountDepthPhysicalRead16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.Weighted15.BoundaryNet
open EAC.ResultI.Count EAC.ResultI.Count.HP EAC.ResultI.Count.HP.Uniform Phase15 Divisor16 EACJensen16 EACJensen16.Raw16
variable {k:ℕ}
def shrink (mid:CR 2)(r:ℝ)(x:Plane):CR 2:=fun j=>(planeHome x j-mid j)/r
theorem unshrink {r:ℝ}(ne:r≠0)(mid:CR 2)(x:Plane):enlarge mid r (shrink mid r x)=planeHome x:=by funext j;dsimp [shrink,enlarge];field_simp;ring
theorem shrink_un {r:ℝ}(ne:r≠0)(mid:CR 2)(u:CR 2):shrink mid r (planeHome.symm (enlarge mid r u))=u:=by
  funext j;simp only [shrink,Homeomorph.apply_symm_apply,enlarge];field_simp;ring
theorem shrink_diff (mid:CR 2)(r:ℝ)(x:Plane):DifferentiableAt ℝ (shrink mid r) x:=by
  apply differentiableAt_pi.mpr;intro j
  change DifferentiableAt ℝ (fun y => (planeHome y j-mid j)/r) x
  simpa only [div_eq_mul_inv] using ((differentiableAt_pi.mp (plane_diff x) j).sub_const (mid j)).mul_const r⁻¹
def cubePart (mid:CR 2)(r:ℝ):Set Plane:={x|Geo.inBox (shrink mid r x)}
theorem guarded_boundary_net {R:CR ((k+1)+1)→CR 3→Prop}(code:codedFibres R):
    ∃K B:ℕ,∀(q:Vec k)(t:ℂ)(F G:Plane→ℂ)(mid:CR 2)(r a:ℝ),0<r→0≤a→
    (∀x∈cubePart mid r,GermRead (R:=R) (F:=F) (G:=G) q t x)→
    (∀x∈cubePart mid r,AnalyticAt ℂ F x ∧AnalyticAt ℂ G x)→
    ∀N:ℕ,0<N→∃c:Fin K→Fin N→CR 2,∀x∈cubePart mid r,x∈depthBoundary F G a→¬F=ᶠ[𝓝 x] 0→
      ∃i j,∀v,|planeHome x v-c i j v|≤r*((N:ℝ)⁻¹*B):=by
  obtain ⟨K,B,est⟩:=uniform_clipped_net (frontier_coded code)
  refine ⟨K,B,?_⟩;intro q t F G mid r a rp ap raw hol N np
  let P:=pack q t (a^2);let A:=clip (frontierCode R) (setup P mid r)
  let S:=cubePart mid r ∩ {x |x∈depthBoundary F G a ∧ ¬F=ᶠ[𝓝 x] 0}
  have agree:A=shrink mid r '' S:=by
    ext u;constructor
    · rintro ⟨ub,e⟩
      let x:=planeHome.symm (enlarge mid r u)
      have idu:shrink mid r x=u:=shrink_un rp.ne' mid u
      have xm:x∈cubePart mid r:=by change Geo.inBox (shrink mid r x);rw [idu];exact ub
      refine ⟨x,⟨xm,(read_frontier ap (raw x xm)).mp ?_⟩,idu⟩
      change frontierCode R P (enlarge mid r u) at e
      simpa only [x,Homeomorph.apply_symm_apply] using e
    · rintro ⟨x,hx,rfl⟩;refine ⟨hx.1,?_⟩
      change frontierCode R P (enlarge mid r (shrink mid r x))
      rw [unshrink rp.ne'];exact (read_frontier ap (raw x hx.1)).mpr hx.2
  have dim:DimLE 1 A:=agree ▸ frontier_dim (shrink mid r) (fun _ h=>h.2.1) (fun x h=>⟨(hol x h.1).1,h.2.2⟩)
    (fun x h=>(hol x h.1).2) (fun x _=>shrink_diff mid r x)
  obtain ⟨c,hc⟩:=est P mid r dim N np
  refine ⟨c,?_⟩;intro x xm xb f0
  have mem:shrink mid r x∈A:=agree ▸ mem_image_of_mem _ (show x∈S from ⟨xm,xb,f0⟩)
  simpa only [unshrink rp.ne',abs_of_pos rp] using hc _ mem
end EAC.ResultI.Weighted15.BoundaryNet
end
