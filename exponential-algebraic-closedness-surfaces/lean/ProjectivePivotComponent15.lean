module
public import ProjectivePivot15
public import StrictTransverse14
@[expose] public section
noncomputable section
open Set Module
namespace EAC.ResultI.Pivot15
open StrictInitial
variable {n:ℕ} {X:Set (Vec n)} {V:Set (Point n)}
theorem dense_pivot (h:ClosedPrime X) (a:Fin n) (some:∃x∈X,x a≠0)
    {f:Vec n→ℂ} (hf:Poly f) (zero:∀x∈X,x a≠0→f x=0):∀x∈X,f x=0 := by
  have hfg:=h.2.2 (fun x=>x a) f (Poly.x a) hf (fun x hx=>by
    by_cases z:x a=0
    · rw [z,zero_mul]
    · rw [zero x hx z,mul_zero])
  exact hfg.resolve_left (fun H=>some.elim fun x ⟨hx,nx⟩=>nx (H x hx))

theorem norm_mem {a:Fin n} {x:Vec n} (cone:∀z∈X,∀t:ℂ,t≠0→t • z∈X) (hx:x∈X) (nx:x a≠0):
    normalize a x∈chart X a := by
  have eq:normalize a x=(x a)⁻¹ • x:=by funext i;change x i/x a=(x a)⁻¹*x i;rw [div_eq_inv_mul]
  exact ⟨eq ▸ cone x hx _ (inv_ne_zero nx),div_self nx⟩

theorem chart_prime (h:ClosedPrime X) (cone:∀z∈X,∀t:ℂ,t≠0→t • z∈X)
    (a:Fin n) (some:∃x∈X,x a≠0):ClosedPrime (chart X a) := by
  obtain ⟨x,xX,nx⟩:=some
  refine ⟨⟨_,norm_mem cone xX nx⟩,?_,?_⟩
  · intro v hv;refine ⟨h.2.1 v (fun f hf hz=>hv f hf (fun z zS=>hz z zS.1)),?_⟩
    exact sub_eq_zero.mp (hv (fun z=>z a-1) ((Poly.x a).sub (Poly.c 1)) (fun z zS=>sub_eq_zero.mpr zS.2))
  intro f g hf hg van
  obtain ⟨k,F,pF,ef⟩:=clear_pivot a hf;obtain ⟨l,G,pG,eg⟩:=clear_pivot a hg
  have annih:=dense_pivot h a ⟨x,xX,nx⟩ (pF.mul pG) (fun z hz ne=>by
    change F z*G z=0;rw [ef z ne,eg z ne];linear_combination ((z a)^k*(z a)^l)*van _ (norm_mem cone hz ne))
  have un {f:Vec n→ℂ} {F:Vec n→ℂ} {k:ℕ} (ef:∀z,z a≠0→F z=(z a)^k*f (normalize a z))
      (zero:∀z∈X,F z=0):∀z∈chart X a,f z=0:=by
    intro z hz;have ne:z a≠0:=hz.2 ▸ one_ne_zero
    have norm:normalize a z=z:=by ext i;simp [normalize,hz.2]
    simpa [ef z ne,hz.2,norm] using zero z hz.1
  exact (h.2.2 F G pF pG annih).imp (un ef) (un eg)

theorem chart_maximal (h:InitialComponent V X) (a:Fin n) (some:∃x∈X,x a≠0)
    {Y:Set (Vec n)} (inc:chart X a⊆Y) (sub:Y⊆boundaryChart V a) (pr:ClosedPrime Y):Y=chart X a := by
  have c:=h.2.2.2.2.2
  have hy:Y⊆infinity V:=fun y yY=>(show y∈chart (infinity V) a from boundary_eq V a ▸ sub yY).1
  have sat:StrictInitial.saturation Y⊆infinity V:=by
    rintro _ ⟨y,yy,t,nt,rfl⟩;exact infinity_cone (hy yy) t nt
  have low:X⊆hull (StrictInitial.saturation Y):=by
    intro v hv f hf haz
    apply dense_pivot h.2.1 a some hf _ v hv
    intro z zX ne
    have mem:=inc (norm_mem c zX ne)
    apply haz z ⟨normalize a z,mem,z a,ne,?_⟩
    funext i;change z i=z a*(z i/z a);field_simp
  have eq:=h.2.2.1 _ low (hull_le_infinity sat) (saturation_prime pr)
  apply Subset.antisymm _ inc;intro y hy'
  exact ⟨eq ▸ subset_hull _ (subset_saturation Y hy'),boundary_unit (sub hy')⟩

theorem chart_moving (h:InitialComponent V X) (a:Fin n) (some:∃x∈X,x a≠0) :
    ¬(chart X a).Subsingleton := by
  rintro single
  obtain ⟨x,xX,nx⟩:=some
  let v:=normalize a x
  have mem:v∈chart X a:=norm_mem h.2.2.2.2.2 xX nx
  have line (j:Fin n):∀y∈X,y j-y a*v j=0 := by
    apply dense_pivot h.2.1 a ⟨x,xX,nx⟩ ((Poly.x j).sub ((Poly.x a).mul (Poly.c (v j))))
    intro y yX ne
    have r:=congrFun (single (norm_mem h.2.2.2.2.2 yX ne) mem) j
    change y j/y a=v j at r
    change y j-y a*v j=0;rw [←r];field_simp;ring
  have sub:Submodule.span ℂ X≤Submodule.span ℂ {v}:=by
    apply Submodule.span_le.mpr;intro y yX
    have eq:y=y a • v:=funext fun j=>sub_eq_zero.mp (line j y yX)
    exact eq ▸ Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton v))
  have lo:=StrictCone.finrank_span_lower h.2.2.2.1
  have hi:=Submodule.finrank_mono sub
  have nv:v≠0:=by intro zero;have z:=mem.2;rw [zero] at z;simpa using z
  rw [finrank_span_singleton nv] at hi;omega

/-- Carries the actual maximal dimension-two cone component across every chart
meeting its nonzero pivot locus. The section is an irreducible component, not
merely an irreducible subset, and its projective direction is nonconstant. -/
theorem component (h:InitialComponent V X) (a:Fin n) (some:∃x∈X,x a≠0):
    chart X a⊆boundaryChart V a ∧ ClosedPrime (chart X a) ∧
    (∀Y,chart X a⊆Y→Y⊆boundaryChart V a→ClosedPrime Y→Y=chart X a) ∧ ¬(chart X a).Subsingleton := by
  rw [boundary_eq]
  refine ⟨fun z hz=>⟨h.1 hz.1,hz.2⟩,chart_prime h.2.1 h.2.2.2.2.2 a some,
    fun Y ix ins pr=>chart_maximal h a some ix ((boundary_eq V a).symm ▸ ins) pr,chart_moving h a some⟩
end EAC.ResultI.Pivot15
end
