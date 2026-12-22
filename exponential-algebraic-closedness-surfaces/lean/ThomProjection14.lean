module
public import ProjectedComponents14
public import ThomSheets14
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff
open Path.RealSigns EAC.ResultI.Count.HP.Uniform Uniform.SurfaceCount Uniform.SurfaceSigns Geo
variable {S I : Type} {n : ℕ}
theorem controlled_path {A : Params (S×ℝ)} (H : ControlledRing A) {q : S→I→ℝ} {v : S→ℝ→Space n}
    (hq : ∀i,A.test (fun z : S×ℝ=>q z.1 i)) (hv : ∀i,A.test (fun z : S×ℝ=>v z.1 z.2 i))
    {F : (I→ℝ)→Set (Space n)} (hF : Format false F) :
    BoundaryFinite (fun z:S×ℝ=>v z.1 z.2∈F (q z.1)) := by
  let k := fun z:S×ℝ=>(q z.1,v z.1 z.2)
  apply sign_boundary H (eliminate (projection tarski_query) hF A k ?_)
  rintro _ (⟨_,⟨j,rfl⟩,rfl⟩|⟨_,⟨j,rfl⟩,rfl⟩)
  · exact ⟨by simpa only [k,Complex.ofReal_re] using hq j,by simpa only [k,Complex.ofReal_im] using A.const 0⟩
  exact ⟨by simpa only [k,Complex.ofReal_re] using hv j,by simpa only [k,Complex.ofReal_im] using A.const 0⟩

def FiberRule (F : (I→ℝ)→Set (Space (n+1))) (q : Equation I n) (tag : Fin (q.natDegree+1)→Fin 3)
    (d : I→ℝ) (v : Space n) (y : ℝ) :=
  |y|≤1 ∧ Local.put y v∈F d ∧ sp q d v≠0 ∧ (sp q d v).eval y=0 ∧
    ∀k:Fin (q.natDegree+1),sgn3 (jetVal q k d (v,y))=tag k

theorem fibre_rule_form {F : (I→ℝ)→Set (Space (n+1))} (hF : Format false F)
    (q : Equation I n) (tag : Fin (q.natDegree+1)→Fin 3)
    {U : Set (α→ℂ)} {d : α→I→ℝ} {v : α→Space n} {y : α→ℝ}
    (hd : V false U d) (hv : V false U v) (hy : T false U y) :
    Form false U (fun a=>FiberRule F q tag (d a) (v a) (y a)) := by
  have box : Form false U (fun a=>|y a|≤1) := by
    apply (Uniform.box_form (z:=fun a (_:Fin 1)=>y a) (fun _=>hy)).congr
    exact fun a=>⟨fun h=>h 0,fun h _=>h⟩
  refine box.conj ((evalFormat hF hd (putTerms hy hv)).conj (Form.conj ?_ ((Uniform.eq (valExpr q hd (putTerms hy hv)) (Uniform.c 0)).conj ?_)))
  · apply (Uniform.ex (fun a t=>(sp q (d a) (v a)).eval t≠0) ?_).congr
    · intro a;constructor
      · rintro ⟨t,h⟩ e;simp [e] at h
      intro h;by_contra! hh;apply h;exact Polynomial.funext fun t=>by simp [hh t]
    exact (Uniform.eq (valExpr q (Uniform.wv hd) (putTerms (Uniform.fresh false U) (Uniform.wv hv))) (Uniform.c 0)).neg
  apply Form.all;intro k
  exact signForm (tag k) (valExpr (derivative^[k.val] q) hd (putTerms hy hv))

def domain (F : (I→ℝ)→Set (Space (n+1))) (q : Equation I n) (tag : Fin (q.natDegree+1)→Fin 3)
    (d : I→ℝ) := {v |∃y,FiberRule F q tag d v y}
theorem domain_form {F : (I→ℝ)→Set (Space (n+1))} (hF : Format false F)
    (q : Equation I n) (tag : Fin (q.natDegree+1)→Fin 3) : Format false (domain F q tag) := by
  let U := joint (parameters I) (vars n)
  have hx : V false U Prod.fst := fun i=>.var (.inl ⟨_,⟨i,rfl⟩,rfl⟩)
  have hv : V false U Prod.snd := fun j=>.var (.inr ⟨_,⟨j,rfl⟩,rfl⟩)
  exact Uniform.ex (fun a y=>FiberRule F q tag a.1 a.2 y)
    (fibre_rule_form hF q tag (Uniform.wv hx) (Uniform.wv hv) (Uniform.fresh false U))

def height (F : (I→ℝ)→Set (Space (n+1))) (q : Equation I n) (tag : Fin (q.natDegree+1)→Fin 3)
    (d : I→ℝ) (v : Space n) : ℝ := by classical exact if h : v∈domain F q tag d then h.choose else 0
theorem height_spec {F : (I→ℝ)→Set (Space (n+1))} {q : Equation I n} {tag : Fin (q.natDegree+1)→Fin 3}
    {d : I→ℝ} {v : Space n} (h : v∈domain F q tag d) : FiberRule F q tag d v (height F q tag d v) := by
  simpa only [height,dite_eq_left h] using h.choose_spec
theorem height_cont (F : (I→ℝ)→Set (Space (n+1))) (q : Equation I n) (tag : Fin (q.natDegree+1)→Fin 3)
    (d : I→ℝ) : ContinuousOn (height F q tag d) (domain F q tag d) := by
  apply thom_continuous q d _ _ tag
  · exact fun v h=>(height_spec h).1
  · exact fun v h=>(height_spec h).2.2.1
  · exact fun v h=>(height_spec h).2.2.2.1
  exact fun v h=>(height_spec h).2.2.2.2
theorem height_eq {F : (I→ℝ)→Set (Space (n+1))} {q : Equation I n} {tag : Fin (q.natDegree+1)→Fin 3}
    {d : I→ℝ} {v : Space n} {y : ℝ} (h : FiberRule F q tag d v y) : height F q tag d v=y := by
  have a := height_spec (show v∈domain F q tag d from ⟨y,h⟩)
  apply weak_unique (d:=q.natDegree) h.2.2.1 natDegree_map_le a.2.2.2.1 h.2.2.2.1
  intro k hk
  apply compatible_of_label
  simpa [jetVal_eq] using (a.2.2.2.2 ⟨k,by omega⟩).trans (h.2.2.2.2 ⟨k,by omega⟩).symm
end EAC.ResultI.Count.HP.Local.Real14.Pfaff
