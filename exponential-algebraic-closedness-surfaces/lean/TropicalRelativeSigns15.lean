module
public import TropicalFiniteCone15
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
namespace EAC.ResultI.StrictCone
open Count.HP.Path.Relative
variable {K:Type} [Field K] [Algebra ℂ K] {n:ℕ} {W:Set (Point n)} {q:(Point n→ℂ)→ₐ[ℂ] K}

theorem trop_eq_generic (hc:ClosedG W) (hq:Generic W q) :
    Trop W=TropAt ℂ (genericCharacter hc hq) := by
  have rel (m) (a:Rows m n) (c:Fin m→ℂ) :
      (∑i,algebraMap ℂ K (c i)*(genericCharacter hc hq).val (a i))=0 ↔
      ∀p∈W,∑i,c i*chi (a i) p.2=0 := by
    let F:MvPolynomial (Coord m) ℂ:=∑i,C (c i)*X (.inr i)
    have qe:= q_eval q (fun p=>coords (pairMap a p)) F
    change q (fun p=>eval (coords (pairMap a p)) F)=_ at qe
    have right:aeval (fun i=>q (fun p=>coords (pairMap a p) i)) F =
        ∑i,algebraMap ℂ K (c i)*(genericCharacter hc hq).val (a i):=by
      simp [F,genericCharacter_val,values,signals,character,coords,pairMap,monMap]
    rw [←right,←qe]
    have eq (p):eval (coords (pairMap a p)) F=∑i,c i*chi (a i) p.2:=by simp [F,coords,pairMap,monMap]
    constructor
    · intro h p hp
      rw [←eq]
      exact q_project hc hq a (poly_eval F) h p hp
    · intro h;apply hq.1;intro p hp;rw [eq];exact h p hp
  ext w;exact ⟨fun h m a inj c nc van=>h m a inj c nc ((rel m a c).mp van),
                fun h m a inj c nc van=>h m a inj c nc ((rel m a c).mpr van)⟩

/-- Two levels of strict integral sign tests lift to ONE actual tropical
weight. First take the relative tropicalization over an arbitrary
intermediate coefficient field A. Then impose any second-level signs
coming from elements of A, at any independent ambient base weight.
No rank-one valuation realization or tropical compactification required. -/
theorem relative_open_cone_lift (hc:ClosedG W) (hq:Generic W q) (A:IntermediateField ℂ K)
    (u v:Fin n→ℝ) (rel:u∈TropAt A (genericCharacter hc hq)) (base:v∈Trop W)
    {I J:Type} [Fintype I] [Fintype J] (a:I→Row n) (b:J→Row n)
    (ha:∀i,wt (a i) u<0) (hb:∀j,wt (b j) v<0)
    (coeff:∀j,(genericCharacter hc hq).val (b j)∈A) :
    ∃w∈Trop W,(∀i,wt (a i) w≤ -1) ∧ (∀j,wt (b j) w≤ -1) := by
  classical
  let t:=genericCharacter hc hq
  let S:= {x:K|∃l:A,∃y∈NegSet t u,x=(l:K)*y}
  let T:= {x:A|(x:K)∈NegSet t v}
  have safe: (1:K)∉Submodule.span A S:=by
    apply mt (show (1:K)∈Submodule.span A S → (1:K)∈Submodule.span A (NegSet t u) from ?_)
      ((tropAt_iff_negative t u).mp rel)
    apply Submodule.span_le.mpr
    rintro _ ⟨l,y,hy,rfl⟩
    exact (Submodule.span A (NegSet t u)).smul_mem l (Submodule.subset_span hy)
  have pr:(1:A)∉Submodule.span ℂ T:=by
    rw [trop_eq_generic hc hq] at base
    apply mt (show (1:A)∈Submodule.span ℂ T → (1:K)∈Submodule.span ℂ (NegSet t v) from ?_)
      ((tropAt_iff_negative t v).mp base)
    let f:=A.val.toLinearMap
    have le:Submodule.span ℂ T ≤ (Submodule.span ℂ (NegSet t v)).comap f :=
      Submodule.span_le.mpr fun _ h=>Submodule.subset_span h
    exact fun h=>le h
  have ms:∀x∈S,∀y∈S,x*y∈S:=by
    rintro _ ⟨l,x,hx,rfl⟩ _ ⟨m,y,hy,rfl⟩
    exact ⟨l*m,x*y,negSet_mul t u _ hx _ hy,by change _=((l:K)*m)*(x*y);ring⟩
  have mt':∀x∈T,∀y∈T,x*y∈T:=by intro x hx y hy;exact negSet_mul t v _ hx _ hy
  have ab:∀x∈S,∀y∈T,x*(y:K)∈S:=by
    rintro _ ⟨l,x,hx,rfl⟩ y _
    exact ⟨l*y,x,hx,by change _=((l:K)*y)*x;ring⟩
  obtain ⟨V,vc,vs,vt⟩:=cone_refines_parameters A S T ms mt' ab safe pr
  let c:I⊕J→Row n:=Sum.elim a b
  have van :∀i,t.val (c i)∈V.nonunits:=by
    rintro (i|j)
    · exact vs ⟨1,t.val (a i),⟨⟨a i,ha i⟩,rfl⟩,(one_mul _).symm⟩
    · exact vt ⟨t.val (b j),coeff j⟩ ⟨⟨b j,hb j⟩,rfl⟩
  obtain ⟨w,hw,all⟩:=finite_cone_realized hc c (actual_character_small hc hq c V vc van)
  exact ⟨w,hw,fun i=>all (.inl i),fun j=>all (.inr j)⟩

end EAC.ResultI.StrictCone
end
