module
public import TropicalLogFan15
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
namespace EAC.ResultI.StrictCone
open EAC.ResultI.Count Count.HP Count.HP.Uniform Count.HP.Local.Real14 Count.HP.Local.Real14.Pfaff
variable {n:ℕ}

private theorem point_semialgebraic {W:Set (Point n)} (hc:ClosedG W) {α:Type} {U:Set (α→ℂ)}
    {p:α→Point n} (h:∀i,Expr false U (fun x=>coords (p x) i)) : Form false U (fun x=>p x∈W) := by
  obtain ⟨S,hS⟩:=equations_fin hc
  simp_rw [hS]
  exact Form.conj (Form.all _ fun i=>(Form.eq (h (.inr i)) (.const 0)).neg)
    (Form.every S _ fun Q=>Form.eq (Expr.poly (poly_eval Q) h) (.const 0))

def boxProfile (W:Set (Point n)) : Set (WeightCone (n+1)) :=
  {v|∃p∈W,∀i:Fin n,(v i.succ)^2≤(v 0)^2*‖p.2 i‖^2 ∧ ‖p.2 i‖^2≤(v 0)^2*(v i.succ)^2}

private theorem exprNormSq {α:Type} {U:Set (α→ℂ)} {f:α→ℂ} (h:Expr false U f):
    Expr false U (fun x=>(‖f x‖^2:ℝ)):=by
  let im:Expr false U (fun x=>((f x).im:ℂ)):=by
    simpa [Complex.mul_re] using ((Expr.const (b:=false) (U:=U) (-Complex.I)).mul h).re
  have e: (fun x:α=>((‖f x‖^2:ℝ):ℂ))=(fun x=>(↑(f x).re:ℂ)*(↑(f x).re:ℂ)+(↑(f x).im:ℂ)*(↑(f x).im:ℂ)):=by
    funext x;simp only [Complex.sq_norm,Complex.normSq_apply,Complex.ofReal_add,Complex.ofReal_mul]
  rw [e]
  exact (h.re.mul h.re).add (im.mul im)

theorem boxProfile_semipoly {W:Set (Point n)} (hc:ClosedG W) : semipoly (boxProfile W) := by
  let U:=HP.joint (parameters Empty) (vars (n+1))
  let F:=fun _:Empty→ℝ=>boxProfile W
  have form:Format false F:=by
    change Form false U (fun z=>∃p:Point n,p∈W ∧ ∀i:Fin n,(z.2 i.succ)^2≤(z.2 0)^2*‖p.2 i‖^2 ∧ ‖p.2 i‖^2≤(z.2 0)^2*(z.2 i.succ)^2)
    apply Form.ex (n:=n) (P:=fun z : ((Empty→ℝ)×Space (n+1))×Point n=>z.2∈W ∧ ∀i:Fin n,(z.1.2 i.succ)^2≤(z.1.2 0)^2*‖z.2.2 i‖^2 ∧ ‖z.2.2 i‖^2≤(z.1.2 0)^2*(z.1.2 i.succ)^2)
    let p:=fun (z:((Empty→ℝ)×Space (n+1))×Point n)=>z.2
    have cp (j:Coord n) : Expr false (extra U n) (fun z=>coords (p z) j):=.var (.inr ⟨j,rfl⟩)
    let x:=fun (z:((Empty→ℝ)×Space (n+1))×Point n)=>z.1.2
    have cx (i:Fin (n+1)): Expr false (extra U n) (fun z=>((x z i:ℝ):ℂ)):=
      .var (.inl ⟨_,.inr ⟨_,⟨i,rfl⟩,rfl⟩,rfl⟩)
    refine (point_semialgebraic hc cp).conj (Form.all _ fun i=>?_ )
    have nb:=exprNormSq (cp (.inr i))
    have h0:Expr false (extra U n) (fun z=>((x z 0)^2:ℝ)):=by simpa only [pow_two,Complex.ofReal_mul] using (cx 0).mul (cx 0)
    have hi:Expr false (extra U n) (fun z=>((x z i.succ)^2:ℝ)):=by simpa only [pow_two,Complex.ofReal_mul] using (cx i.succ).mul (cx i.succ)
    apply (((Form.lt (h0.mul nb) hi).neg).conj ((Form.lt (h0.mul hi) nb).neg)).congr
    intro z
    simp only [not_lt,←Complex.ofReal_mul,Complex.ofReal_re]
    rfl
  obtain ⟨m,P,Q,d⟩:=Compile.signs_of_format form
  let q:Empty→ℝ:=Empty.elim
  exact ⟨m,fun i=>specialise q (P i),Q,fun v=>d (q,v)⟩

/-- The asymptotic logarithmic limit directions of any complex affine toric
variety form cells of a *finite central rational* arrangement. Construction
works for unbounded fibres and all singular points. -/
def BoxLimits (W:Set (Point n)) :=
  {w:WeightCone n|∀ᶠ ε:ℝ in 𝓝[>] 0,∀ᶠ t:ℝ in atTop,expRay (Fin.cons ε w) t∈boxProfile W}

theorem boxLimits_fan {W:Set (Point n)} (hc:ClosedG W) : SignFan (BoxLimits W) :=
 thin_germ_fan (ray_sign_fan (boxProfile_semipoly hc))

end EAC.ResultI.StrictCone
end
