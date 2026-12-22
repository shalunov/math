module
public import StrictCodedFreezing15
public import VectorSample14
public import StrictDefinableAngle15
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count Count.HP Count.HP.Geo Count.HP.Uniform Count.HP.Uniform.SurfaceCount
variable {n d k:ℕ} {α:Type} {U:Set (α→ℂ)} {flag:Bool}
theorem code_plug {S:Set (Vec d×Vec n)} (sc:ComplexCode S) {z:α→Vec d} {y:α→Vec n}
    (hz:∀j,Expr flag U (fun a=>z a j)) (hy:∀j,Expr flag U (fun a=>y a j)):
    Form flag U (fun a=>(z a,y a)∈S):=by
  let W:Set (Vec d×Vec n→ℂ):={f|(∃j,f=fun v=>v.1 j) ∨∃j,f=fun v=>v.2 j}
  have h:Form false W (fun v=>(v.1,v.2)∈S):=sc (fun j=>.var (.inl ⟨j,rfl⟩)) (fun j=>.var (.inr ⟨j,rfl⟩))
  apply h.subst_input (by simp) (fun a=>(z a,y a))
  rintro _ (⟨j,rfl⟩|⟨j,rfl⟩)
  · exact hz j
  · exact hy j

theorem tlog {t:α→ℝ} (ht:T true U t):T true U (fun a=>Real.log (t a)):=by
  simpa only [T,Complex.log_re,Complex.norm_real,Real.norm_eq_abs,Real.log_abs] using (ht.log rfl).re
theorem tplus {t s:α→ℝ} (ht:T flag U t) (hs:T flag U s):T flag U (fun a=>t a+s a):=by
  simpa only [T,Complex.ofReal_add] using ht.add hs
theorem ttimes {t s:α→ℝ} (ht:T flag U t) (hs:T flag U s):T flag U (fun a=>t a*s a):=by
  simpa only [T,Complex.ofReal_mul] using ht.mul hs
theorem tpower {t:α→ℝ} (ht:T flag U t) (k:ℕ):T flag U (fun a=>t a^k):=by
  simpa only [T,Complex.ofReal_pow] using expr_pow ht k
theorem tle {t s:α→ℝ} (ht:T flag U t) (hs:T flag U s):Form flag U (fun a=>t a≤s a):=
  (Uniform.lt hs ht).neg.congr fun _=>not_lt
theorem tabsle {t s:α→ℝ} (ht:T flag U t) (hs:T flag U s):Form flag U (fun a=>|t a|≤s a):=by
  have neg:T flag U (fun a=> -s a):=by simpa only [zero_sub] using Uniform.sub (c 0) hs
  exact ((tle neg ht).conj (tle ht hs)).congr fun _=>abs_le.symm

/-- Finite union of closed polyhedral cells, with independent finite inequality
lists and real coefficients. Dilation by ell has already been taken in the bounds. -/
structure Cells (k:ℕ) where
  count:ℕ
  walls:Fin count→ℕ
  normal:∀i,Fin (walls i)→Space k
  offset:∀i,Fin (walls i)→ℝ
def Cells.contains (C:Cells k) (ell:ℝ) (rho:Space k):Prop:=
  ∃i,∀j,(∑l,C.normal i j l*rho l)≤ell*C.offset i j
theorem Cells.syntax (C:Cells k) {ell:α→ℝ} {rho:α→Space k}
    (he:T flag U ell) (hr:V flag U rho):Form flag U (fun a=>C.contains (ell a) (rho a)):=by
  apply Capture14.form_some;intro i;apply Form.all;intro j
  apply tle _ (ttimes he (c _))
  simpa only [T,Complex.ofReal_sum,Complex.ofReal_mul] using
    (Expr.sum Finset.univ (fun a l=>(C.normal i j l:ℂ)*(rho a l:ℂ)) (fun l=>(Expr.const _).mul (hr l)))
def plotPoint (b:Fin d→ℝ) (R:ℝ) (v:Space d):Vec (d+1):=Fin.cons (1/(R:ℂ)) (fun i=>Complex.I*(b i:ℂ)+(v i:ℂ))
theorem plot_form (b:Fin d→ℝ) {R:α→ℝ} {v:α→Space d} (rt:T flag U R) (vf:V flag U v):
    ∀i,Expr flag U (fun a=>plotPoint b (R a) (v a) i):=by
  intro i;cases i using Fin.cases with
  | zero=>exact (Expr.const 1).div rt
  | succ i=>exact (Expr.const _).add (vf i)

def displacement (M:ℕ) (R:ℝ):ℝ:= R^M/R+Real.log R
def nearRay (M:ℕ) (C:ℝ) (r:Space k) (R:ℝ) (rho:Space k):Prop:=
  ∀i,|rho i-R^M*r i|≤C*displacement M R
theorem ray_form (M:ℕ) (C:ℝ) (r:Space k) {R:α→ℝ} {rho:α→Space k}
    (ht:T true U R) (hr:V true U rho):Form true U (fun a=>nearRay M C r (R a) (rho a)):=by
  apply Form.all;intro i
  exact tabsle (Uniform.sub (hr i) (ttimes (tpower ht M) (c _))) (ttimes (c _) (tplus (Uniform.div (tpower ht M) ht) (tlog ht)))
theorem add_terms (A:Rows k n) {y:α→Vec n} (hy:∀i,Expr flag U (fun a=>y a i)):
    ∀i,Expr flag U (fun a=>addMap A (y a) i):=fun i=>Expr.sum Finset.univ _ (fun j=>(Expr.const _).mul (hy j))
end EAC.ResultI.Phase15
end
