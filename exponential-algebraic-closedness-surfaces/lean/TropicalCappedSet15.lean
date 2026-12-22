module
public import TropicalAmoebaFan15
public import TropicalActualPlaces15
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
namespace EAC.ResultI.StrictCone
open EAC.ResultI.Count Count.HP Count.HP.Uniform Count.HP.Local.Real14 Count.HP.Local.Real14.Pfaff
variable {n:ℕ} {J:Type} [Fintype J]

private theorem point_semialgebraic {W:Set (Point n)} (hc:ClosedG W) {α:Type} {U:Set (α→ℂ)}
    {p:α→Point n} (h:∀i,Expr false U (fun x=>coords (p x) i)) : Form false U (fun x=>p x∈W) := by
  obtain ⟨S,hS⟩:=equations_fin hc
  simp_rw [hS]
  exact Form.conj (Form.all _ fun i=>(Form.eq (h (.inr i)) (.const 0)).neg)
    (Form.every S _ fun Q=>Form.eq (Expr.poly (poly_eval Q) h) (.const 0))

private theorem exprNormSq {α:Type} {U:Set (α→ℂ)} {f:α→ℂ} (h:Expr false U f):
    Expr false U (fun x=>(‖f x‖^2:ℝ)):=by
  let im:Expr false U (fun x=>((f x).im:ℂ)):=by
    simpa [Complex.mul_re] using ((Expr.const (b:=false) (U:=U) (-Complex.I)).mul h).re
  have e: (fun x:α=>((‖f x‖^2:ℝ):ℂ))=(fun x=>(↑(f x).re:ℂ)*(↑(f x).re:ℂ)+(↑(f x).im:ℂ)*(↑(f x).im:ℂ)):=by
    funext x;simp only [Complex.sq_norm,Complex.normSq_apply,Complex.ofReal_add,Complex.ofReal_mul]
  rw [e]
  exact (h.re.mul h.re).add (im.mul im)


private theorem exprChar {α:Type} {U:Set (α→ℂ)} {f:α→Vec n}
    (h:∀i,Expr false U (fun x=>f x i)) (a:Row n) :
    Expr false U (fun x=>chi a (f x)) := by
  classical
  have pw (i) (k:ℕ) : Expr false U (fun x=>f x i^k):=by
    induction k with
    | zero =>simpa using (Expr.const (b:=false) (U:=U) 1)
    | succ k ih=>simp only [pow_succ];exact ih.mul (h i)
  have zp (i) (v:ℤ):Expr false U (fun x=>f x i^v):=by
    cases v with
    | ofNat k=>simpa using pw i k
    | negSucc k=>simpa [one_div,zpow_negSucc] using (Expr.const (b:=false) (U:=U) 1).div (pw i (k+1))
  unfold chi
  generalize (Finset.univ:Finset (Fin n))=B
  induction B using Finset.induction_on with
  | empty=>simpa using (Expr.const (b:=false) (U:=U) 1)
  | @insert i T ni ih=>simp only [Finset.prod_insert ni];exact (zp _ _).mul ih

def capProfile (W:Set (Point n)) (a:J→Row n) : Set (WeightCone 2) :=
  {v|∃p∈W,(∀i:Fin n,‖p.2 i‖^2≤(v 1)^2 ∧ 1≤(v 1)^2*‖p.2 i‖^2) ∧
         ∀j,(v 0)^2*‖chi (a j) p.2‖^2≤1}

theorem capProfile_semipoly {W:Set (Point n)} (hc:ClosedG W) (a:J→Row n) :
    semipoly (capProfile W a) := by
  let U:=HP.joint (parameters Empty) (vars 2)
  let F:=fun _:Empty→ℝ=>capProfile W a
  have form:Format false F:=by
    change Form false U (fun z=>∃p:Point n,p∈W ∧ (∀i:Fin n,‖p.2 i‖^2≤(z.2 1)^2 ∧ 1≤(z.2 1)^2*‖p.2 i‖^2) ∧ ∀j,(z.2 0)^2*‖chi (a j) p.2‖^2≤1)
    apply Form.ex (n:=n) (P:=fun z : ((Empty→ℝ)×Space 2)×Point n=>z.2∈W ∧ (∀i:Fin n,‖z.2.2 i‖^2≤(z.1.2 1)^2 ∧ 1≤(z.1.2 1)^2*‖z.2.2 i‖^2) ∧ ∀j,(z.1.2 0)^2*‖chi (a j) z.2.2‖^2≤1)
    let p:=fun (z:((Empty→ℝ)×Space 2)×Point n)=>z.2
    have cp (j:Coord n) : Expr false (extra U n) (fun z=>coords (p z) j):=.var (.inr ⟨j,rfl⟩)
    let x:=fun (z:((Empty→ℝ)×Space 2)×Point n)=>z.1.2
    have cx (i:Fin 2): Expr false (extra U n) (fun z=>((x z i:ℝ):ℂ)):=
      .var (.inl ⟨_,.inr ⟨_,⟨i,rfl⟩,rfl⟩,rfl⟩)
    have cs (i:Fin 2):Expr false (extra U n) (fun z=>((x z i)^2:ℝ)):=by simpa only [pow_two,Complex.ofReal_mul] using (cx i).mul (cx i)
    refine (point_semialgebraic hc cp).conj ((Form.all _ fun i=>?_).conj (Form.all _ fun j=>?_))
    · have nb:=exprNormSq (cp (.inr i))
      apply (((Form.lt (cs 1) nb).neg).conj ((Form.lt ((cs 1).mul nb) (.const 1)).neg)).congr
      intro z;simp only [not_lt,←Complex.ofReal_mul,Complex.ofReal_re,Complex.one_re];rfl
    · have nb:=exprNormSq (exprChar (f:=fun z:((Empty→ℝ)×Space 2)×Point n=>z.2.2) (fun i=>cp (.inr i)) (a j))
      apply ((Form.lt (.const 1) ((cs 0).mul nb)).neg).congr
      intro z;simp only [not_lt,←Complex.ofReal_mul,Complex.ofReal_re,Complex.one_re];rfl
  obtain ⟨m,P,Q,d⟩:=Compile.signs_of_format form
  let q:Empty→ℝ:=Empty.elim
  exact ⟨m,fun i=>specialise q (P i),Q,fun v=>d (q,v)⟩

end EAC.ResultI.StrictCone
end
