module
public import StrictPrincipalDense14
public import TropicalUnion15
@[expose] public section
noncomputable section
open Set MvPolynomial
namespace EAC.ResultI.Phase15
open Normal14 StrictCone
variable {n:ℕ} {W:Set (Point n)}
def equationCut (W:Set (Point n)) (f:(Coord n→ℂ)→ℂ):Set (Point n):={p|p∈W∧f (coords p)=0}
theorem equation_closed (cl:ClosedG W) {f:(Coord n→ℂ)→ℂ} (hf:Poly f):ClosedG (equationCut W f):=by
  refine ⟨fun p hp=>cl.1 _ hp.1,?_⟩
  intro p tor hz;exact ⟨cl.2 _ tor (fun g hg van=>hz _ hg (fun z hz=>van _ hz.1)),hz f hf (fun z hz=>hz.2)⟩
theorem cut_strict {f:(Coord n→ℂ)→ℂ} (hf:Poly f) (live:¬∀p∈W,f (coords p)=0):
    vanishing W < vanishing (equationCut W f):=by
  refine lt_of_le_not_ge (fun a ha p hp=>ha p hp.1) ?_
  intro imp
  obtain ⟨Q,hQ⟩:=as_polynomial hf
  have mem:Q∈vanishing (equationCut W f):=fun p hp=>(hQ _).symm.trans hp.2
  exact live (fun p hp=>(hQ _).trans (imp mem p hp))

/-- Finite decomposition of every closed SUBSET OF THE TORUS CHART in the
original paper's exact polynomial-test definition; no algebraic closure
across the toric boundary and no imported decomposition hypothesis. -/
theorem finite_closed_components (W:Set (Point n)) (cl:ClosedG W):
    ∃C:Finset (Set (Point n)),(∀A∈C,ClosedG A∧Irred A) ∧ W=⋃A∈C,A:=by
  classical
  suffices aux:∀I:Ideal (MvPolynomial (Coord n) ℂ),∀W:Set (Point n),vanishing W=I→ClosedG W→
      ∃C:Finset (Set (Point n)),(∀A∈C,ClosedG A∧Irred A) ∧ W=⋃A∈C,A by exact aux _ W rfl cl
  intro I
  refine wellFounded_gt.induction (C:=fun I:Ideal (MvPolynomial (Coord n) ℂ)=>∀W:Set (Point n),vanishing W=I→ClosedG W→∃C:Finset (Set (Point n)),(∀A∈C,ClosedG A∧Irred A)∧W=⋃A∈C,A) I ?_
  intro I ih
  · intro W eq cl;subst I
    by_cases ne:W.Nonempty
    · by_cases irr:Irred W
      · exact ⟨{W},by simpa using And.intro cl irr,by simp⟩
      · have fail : ¬∀ f g, Poly f → Poly g → (∀p∈W,f (coords p)*g (coords p)=0) → (∀p∈W,f (coords p)=0) ∨ (∀p∈W,g (coords p)=0):=fun pr=>irr ⟨ne,pr⟩
        push Not at fail
        obtain ⟨f,g,pf,pg,van,nf,ng⟩:=fail
        obtain ⟨A,aa,ae⟩:=ih _ (cut_strict pf (by simpa using nf)) _ rfl (equation_closed cl pf)
        obtain ⟨B,bb,be⟩:=ih _ (cut_strict pg (by simpa using ng)) _ rfl (equation_closed cl pg)
        refine ⟨A∪B,fun a ha=>(Finset.mem_union.mp ha).elim (aa a) (bb a),?_⟩
        have e:W=equationCut W f∪equationCut W g:=by
          ext p;constructor
          · intro h;rcases mul_eq_zero.mp (van p h) with v|v
            · exact Or.inl ⟨h,v⟩
            · exact Or.inr ⟨h,v⟩
          · rintro (h|h)<;>exact h.1
        rw [e,ae,be];ext p;simp only [mem_union,mem_iUnion,Finset.mem_union]
        constructor
        · rintro (⟨a,ha,hp⟩|⟨a,ha,hp⟩)
          · exact ⟨a,Or.inl ha,hp⟩
          · exact ⟨a,Or.inr ha,hp⟩
        · rintro ⟨a,ha|ha,hp⟩
          · exact Or.inl ⟨a,ha,hp⟩
          · exact Or.inr ⟨a,ha,hp⟩
    · exact ⟨∅,by simp,by simpa using not_nonempty_iff_eq_empty.mp ne⟩
end EAC.ResultI.Phase15
end
