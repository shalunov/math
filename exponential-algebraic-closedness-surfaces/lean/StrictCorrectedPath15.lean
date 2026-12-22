module
public import StrictMovingCode15
public import StrictPhysicalPhase15
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count Count.HP Count.HP.Geo Count.HP.Uniform Count.HP.Uniform.SurfaceCount StrictCone StrictCone.Freeze15
variable {n d k:ℕ} {α:Type} {U:Set (α→ℂ)}
structure Correction (n d k:ℕ) where
  M:ℕ
  positive:0<M
  C:ℝ
  b:Space d
  r:Space k
  A:Rows k n
  base:Fin d→Fin k
  cells:Cells k
def Correction.level (D:Correction n d k) (R:ℝ) (v:Space d) (y:Vec n):Prop:=
  let rho:=fun i=>(addMap D.A y i).re
  D.cells.contains (Real.log R) rho ∧ nearRay D.M D.C D.r R rho ∧
    ∀j,rho (D.base j)=R^D.M*(width D.M D.C R*v j)
def Correction.arg (D:Correction n d k) := pathArg D.M D.C D.b
def Correction.feasible (D:Correction n d k) (f:Vec (d+1)→Vec n):Prop:=
  ∀ᶠ R:ℝ in atTop,∃ v,inBox v ∧ D.level R v (f (D.arg R v))
theorem width_form (M:ℕ) (C:ℝ) {t:α→ℝ} (ht:T true U t):T true U (fun a=>width M C (t a)):=
  ttimes (c _) (tplus (Uniform.div (c 1) ht) (Uniform.div (tlog ht) (tpower ht M)))
theorem Correction.level_form (D:Correction n d k) {R:α→ℝ} {v:α→Space d} {y:α→Vec n}
    (rt:T true U R) (vf:V true U v) (yf:∀j,Expr true U (fun a=>y a j)):
    Form true U (fun a=>D.level (R a) (v a) (y a)):=by
  have rho:V true U (fun a i=>(addMap D.A (y a) i).re):=fun i=>(add_terms D.A yf i).re
  refine (D.cells.syntax (tlog rt) rho).conj ((ray_form D.M D.C D.r rt rho).conj ?_)
  apply Form.all;intro j
  exact Uniform.eq (rho _) (ttimes (tpower rt _) (ttimes (width_form _ _ rt) (vf j)))
theorem Correction.search (D:Correction n d k) {S:Set (Vec (d+1)×Vec n)} (sc:ComplexCode S):
    ManyCapture14.VectorRel true (fun _:Fin 0→ℝ=>fun R v=>∃y,(D.arg R v,y)∈S ∧D.level R v y):=by
  intro α U x R v _ ht hv
  apply complex_ex
  let y (a:α×Point n):=a.2.1
  have yf (i):Expr true (extra U n) (fun a=>y a i):=.var (.inr ⟨.inl i,rfl⟩)
  have rf:=old ht n
  have vf:=fun i=>old (hv i) n
  exact (code_plug sc (path_form D.M D.C D.b rf vf) yf).conj (D.level_form rf vf yf)
abbrev unaryCurve (g:ℝ→Space d):=Curve true (fun _:Fin 0→ℝ=>g)
/-- Selection of an actual nonlinear zero on the given finite union of transverse
cells. Only pointwise feasibility is needed; no algorithm, continuity, choice of
parameter, selection oracle, or definable graph of a solution is assumed. -/
theorem Correction.select (D:Correction n d k) {f:Vec (d+1)→Vec n} (fc:CodedPuncturedAt f (Freeze15.center D.b))
    (feas:D.feasible f):
    ∃g:ℝ→Space d,unaryCurve g ∧
    (∀ᶠ R in atTop,inBox (g R) ∧D.level R (g R) (f (D.arg R (g R)))) ∧
    Tendsto (fun R=>D.arg R (g R)) atTop (𝓝 (Freeze15.center D.b)):=by
  obtain ⟨S,sc,unique⟩:=coded_args D.M D.positive D.C D.b fc
  obtain ⟨G,cg,sel⟩:=ManyCapture14.sample_vector (of_unary Count.HP.Path.native_unary) d (R:=fun _:Fin 0→ℝ=>fun R v=>∃y,(D.arg R v,y)∈S ∧D.level R v y) (D.search sc)
  have coords:unaryCurve (G 0):=by
    intro j α U x t y _ ht hy
    exact cg j (x:=fun _=>0) (fun i=>Fin.elim0 i) ht hy
  have good:∀ᶠ R:ℝ in atTop,inBox (G 0 R) ∧ D.level R (G 0 R) (f (D.arg R (G 0 R))):=by
    filter_upwards [unique,feas] with R eq any
    obtain ⟨v,bv,p⟩:=any
    obtain ⟨b,w,iw,pw⟩:=sel 0 R ⟨v,bv,_,(eq v bv _).2 rfl,p⟩
    exact ⟨b,(eq _ b w).1 iw ▸ pw⟩
  refine ⟨G 0,coords,good,?_⟩
  intro E hE
  change ∀ᶠ t:ℝ in atTop, D.arg t (G 0 t)∈E
  filter_upwards [all_args_near D.M D.positive D.C D.b hE,good] with R all ok
  exact all _ ok.1
end EAC.ResultI.Phase15
end
