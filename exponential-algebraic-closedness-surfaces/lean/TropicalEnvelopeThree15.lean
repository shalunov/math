module
public import TropicalCurveFlats15
@[expose] public section
noncomputable section
open Set Matrix Module
namespace EAC.ResultI.StrictCone
variable {n k : ℕ} {X:Set (Vec n)} {V W:Set (Point n)}
theorem kernel_parts (D:Rows k n) {z:Vec n} (hz:z∈(integralRows D).ker):
    (fun j=>(z j).re)∈(realRows D).ker ∧ (fun j=>(z j).im)∈(realRows D).ker:=by
  have he:=(integralRows_apply D z).symm.trans (show integralRows D z=0 from hz)
  constructor
  · funext j; have eq:=congrArg Complex.re (congrFun he j);simpa [realRows_coord,wt,addMap,lin,Complex.mul_re] using eq
  · funext j; have eq:=congrArg Complex.im (congrFun he j);simpa [realRows_coord,wt,addMap,lin,Complex.mul_im] using eq

theorem goodDirection_of_two_facets (hx:InitialComponent V X) (H:Submodule ℂ (Vec n))
    (rank:2≤finrank ℂ H) (sub:H≤Submodule.span ℂ X) (P:Rows k n)
    (inside:H≤(integralRows P).ker)
    (full:∀a:Row n,(∀x∈H,lin a x=0)→∀z∈(integralRows P).ker,lin a z=0)
    (A B:Rows 2 n) (ai:Indep A) (ar:(RegularFlat W A).Nonempty)
    (bi:Indep B) (br:(RegularFlat W B).Nonempty) (edge:RelativeConormal P A B)
    (sep:∀x∈(realRows P).ker,x∈(realRows A).ker → x∈(realRows B).ker → x=0): GoodDirection W X:=by
  classical
  by_contra no
  have bad (D:Rows 2 n) (di:Indep D) (reg:(RegularFlat W D).Nonempty): H.map (integralRows D)≠⊤:=by
    intro all;apply no
    refine ⟨D,di,projected_dominance hx.2.1 hx.2.2.2.2.2 ?_,reg⟩
    exact top_unique (all ▸ (Submodule.map_mono sub : H.map (integralRows D)≤_))
  have eq:=normals_stick H P inside full (bad A ai ar) (bad B bi br) edge
  rw [restrictedNormals,restrictedNormals,LinearMap.range_dualMap_eq_dualAnnihilator_ker,LinearMap.range_dualMap_eq_dualAnnihilator_ker] at eq
  have same:=Subspace.dualAnnihilator_inj.mp eq
  let g:=(integralRows A).comp H.subtype
  have sm:=small_normals H A (bad A ai ar)
  have sk:finrank ℂ g.range ≤1:=by rwa [restrictedNormals,LinearMap.finrank_range_dualMap_eq_finrank_range] at sm
  have rk:=g.finrank_range_add_finrank_ker
  have nk:g.ker≠⊥:=by intro eq;rw [eq,finrank_bot,add_zero] at rk;omega
  obtain ⟨x,ha,nx⟩:=Submodule.exists_mem_ne_zero_of_ne_bot nk
  have hb:x∈((integralRows B).comp H.subtype).ker:=same ▸ ha
  obtain ⟨rP,iP⟩:=kernel_parts P (inside x.2)
  obtain ⟨rA,iA⟩:=kernel_parts A (z:=x.val) ha
  obtain ⟨rB,iB⟩:=kernel_parts B (z:=x.val) hb
  have zr:=sep _ rP rA rB
  have zi:=sep _ iP iA iB
  apply nx;apply Subtype.ext;funext i;apply Complex.ext
  · exact congrFun zr i
  · exact congrFun zi i

/-- For every n=k+3, any rational envelope of dimension three for a
complex subspace of additive directions of dimension ≥2 suffices.
The actual rank-two regular toric flat is found in the original W. -/
theorem goodDirection_envelope_three {X:Set (Vec (k+3))} {V W:Set (Point (k+3))} {R}
    (fib:FiberModel V R W) (hx:InitialComponent V X) (H:Submodule ℂ (Vec (k+3)))
    (rank:2≤finrank ℂ H) (sub:H≤Submodule.span ℂ X) (P:Rows k (k+3)) (pi:Indep P)
    (inside:H≤(integralRows P).ker)
    (full:∀a:Row (k+3),(∀x∈H,lin a x=0)→∀z∈(integralRows P).ker,lin a z=0)
    (dom:Dominant W (fun p=>monMap P p.2)):GoodDirection W X := by
  obtain ⟨A,B,ai,ar,bi,br,edge,sep⟩:=two_curve_flats fib P pi dom
  exact goodDirection_of_two_facets hx H rank sub P inside full A B ai ar bi br edge sep

end EAC.ResultI.StrictCone
end
