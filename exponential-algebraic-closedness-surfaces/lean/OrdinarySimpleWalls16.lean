module
public import OrdinaryWallForms16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
variable {d n:ℕ} {W:Set (Point n)}
theorem equal_kernel_scalar {f g:Cut d}(fn:f≠0)(gn:g≠0)(eq:f.ker=g.ker):
    ∃a:ℝ,a≠0 ∧ g=a • f:=by
  obtain ⟨r,tr⟩:=positive_transverse fn
  let u:=direction r
  have fc:f u≠0:=tr
  have gc:g u≠0:=fun z=>fc (show u∈f.ker from eq.symm ▸ z)
  refine ⟨g u/f u,div_ne_zero gc fc,LinearMap.ext fun x=>?_⟩
  have cut:x-(f x/f u) • u ∈f.ker:=by change f (_-_)=0;simp [fc]
  have gz:g (x-(f x/f u) • u)=0:=show _∈g.ker from eq ▸ cut
  simp only [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at gz
  simp [gz,smul_eq_mul];ring

/-- Reduction by equality of complete wall hyperplanes, not by accidental
equality of values. This prevents simultaneous, correlated transition
layers when smoothing signed chamber indicators. -/
theorem Catalogue.simple {L:Layout W d}(C:Catalogue L):∃D:Catalogue L,
    Set.InjOn (fun f:Cut d=>f.ker) D.walls ∧ D.walls⊆C.walls ∧
    ∀v,regular C.walls v↔regular D.walls v:=by
  let H:=C.walls
  let K:=H.image (fun f:Cut d=>f.ker)
  have one (k:↥K):∃f∈H,(f:Cut d).ker=k.val:=Finset.mem_image.mp k.2
  let rep:=fun k:↥K=>Classical.choose (one k)
  have prop (k:↥K):rep k∈H ∧ (rep k).ker=k.val:=Classical.choose_spec (one k)
  let T:=Finset.univ.image rep
  have sub:T⊆H:=by rintro f hf;obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp hf;exact (prop k).1
  have red:0∉T:=fun z=>C.reduced (sub z)
  let key:=fun a:↥H=>(⟨a.val.ker,Finset.mem_image_of_mem _ a.2⟩:↥K)
  let lift:=fun a:↥H=>(⟨rep (key a),Finset.mem_image_of_mem rep (Finset.mem_univ _)⟩:↥T)
  have sc (a:↥H):∃c:ℝ,c≠0 ∧ a.val=c • (lift a).val:=equal_kernel_scalar
     (fun z=>red (z ▸ (lift a).2)) (fun z=>C.reduced (z ▸ a.2)) (prop (key a)).2
  let coeff:=fun a:↥H=>Classical.choose (sc a)
  have hp (a:↥H):coeff a≠0 ∧ a.val=coeff a • (lift a).val:=Classical.choose_spec (sc a)
  let decode:=fun (s:Code T)(a:↥H)=>if 0<coeff a then s (lift a) else !(s (lift a))
  have regs(v):regular H v ↔ regular T v:=by
    refine ⟨fun h f hf=>h f (sub hf),fun h f hf=>?_⟩
    let a:↥H:=⟨f,hf⟩
    change a.val v≠0;rw [(hp a).2,LinearMap.smul_apply];exact mul_ne_zero (hp a).1 (h _ (lift a).2)
  have right (v)(r:regular T v):decode (label T v)=label H v:=by
    funext a
    have nz:=r _ (lift a).2
    rcases lt_or_gt_of_ne (hp a).1 with l|g <;> rcases lt_or_gt_of_ne nz with l'|g'
    · simp [decode,label,l.not_gt,l'.not_gt,(hp a).2,smul_eq_mul,mul_pos_of_neg_of_neg l l']
    · simp [decode,label,l.not_gt,g',(hp a).2,smul_eq_mul,(mul_neg_of_neg_of_pos l g').not_gt]
    · simp [decode,label,g,l'.not_gt,(hp a).2,smul_eq_mul,(mul_neg_of_pos_of_neg g l').not_gt]
    · simp [decode,label,g,g',(hp a).2,smul_eq_mul,mul_pos g g']
  refine ⟨⟨T,red,fun σ=>C.mass (decode σ),fun v reg=>C.separates v ((regs v).2 reg),?_⟩,?_,sub,regs⟩
  · intro v r U mu j jf;rw [right v r];exact C.counts v ((regs v).2 r) U mu j jf
  intro i hi j hj eq
  obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp hi;obtain ⟨b,_,rfl⟩:=Finset.mem_image.mp hj
  exact congrArg rep (Subtype.ext ((prop a).2.symm.trans (eq.trans (prop b).2)))
end EAC.ResultI.StrictCone.Newton16
end
