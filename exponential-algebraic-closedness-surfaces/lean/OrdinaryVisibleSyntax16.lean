module
public import ECCountCanonicalVisible16
public import StrictFeasibleLevel15
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module
open scoped Classical
namespace EAC.ResultI.Phase15
open Count Count.HP Count.HP.Local Tropical
variable {α:Type}{U:Set (α→ℂ)}{n m:ℕ}
theorem visible_linear_term (A:Space n→L[ℝ]Space m){x:α→Space n}(hx:Tuple U x):Tuple U (fun t=>A (x t)):=by
  intro i;let f:Space n→ₗ[ℝ]ℝ:=(LinearMap.proj i).comp A.toLinearMap
  have h:Term U (fun t=>∑j,weights f j*x t j):=by
    simpa only [Term,Complex.ofReal_sum,Complex.ofReal_mul] using
      (Expr.sum Finset.univ (fun t j=>(weights f j:ℂ)*(x t j:ℂ)) (fun j=>(Expr.const _).mul (hx j)))
  simpa only [eval_weights,f,LinearMap.comp_apply,LinearMap.proj_apply,ContinuousLinearMap.coe_coe] using h
def insideProj (G:Set (Space n))(A:Space n→L[ℝ]Space m)(x:Space n)(r:ℝ)(v:Space m):Prop:=
  ∃y∈G,box y x r ∧ A y=v
theorem inside_syntax {G:Set (Space n)}(hg:Def G)(A:Space n→L[ℝ]Space m)
    {x:α→Space n}{r:α→ℝ}{v:α→Space m}(hx:Tuple U x)(hr:Term U r)(hv:Tuple U v):
    Pred U (fun t=>insideProj G A (x t) (r t) (v t)):=by
  apply Local.exV (fun t y=>y∈G ∧ box y (x t) (r t) ∧ A y=v t)
  let y:=read_tuple U n
  refine (at_tuple hg y).conj ((box_form y (wv hx n) (wc hr n)).conj ?_)
  exact (Form.all _ (fun j=>Uniform.eq (visible_linear_term A y j) (wc (hv j) n))).congr fun _=>funext_iff.symm
def ballInside (G:Set (Space n))(A:Space n→L[ℝ]Space m)(x:Space n)(r:ℝ)(p:Space m)(δ:ℝ):Prop:=
  0<δ ∧ ∀v:Space m,box v p δ→insideProj G A x r v
theorem ballInside_syntax {G:Set (Space n)}(hg:Def G)(A:Space n→L[ℝ]Space m)
    {x:α→Space n}{r:α→ℝ}{p:α→Space m}{δ:α→ℝ}
    (hx:Tuple U x)(hr:Term U r)(hp:Tuple U p)(hd:Term U δ):
    Pred U (fun t=>ballInside G A (x t) (r t) (p t) (δ t)):=by
  refine (Local.lt (lit 0) hd).conj ?_
  apply Local.allV (fun t v=>box v (p t) (δ t)→insideProj G A (x t) (r t) v)
  exact impl (box_form (read_tuple _ _) (wv hp _) (wc hd _)) (inside_syntax hg A (wv hx _) (wc hr _) (read_tuple _ _))
theorem visible_form {G:Set (Space n)}(hg:Def G)(A:Space n→L[ℝ]Space m):Def (visibleLocus G A):=by
  have tests:Pred (vars n) (fun x:Space n=>∀r:ℝ,0<r→∃p:Space m,∃δ:ℝ,ballInside G A x r p δ):=by
    apply Local.allR (fun x r=>0<r→∃p:Space m,∃δ:ℝ,ballInside G A x r p δ)
    let r:=read_tuple (vars n) 1 0
    refine impl (Local.lt (lit 0) r) ?_
    apply Local.exV (fun (t:Space n×Point 1) p=>∃δ:ℝ,ballInside G A t.1 (readV t.2 0) p δ)
    apply Local.exR (fun (t:(Space n×Point 1)×Point m) δ=>ballInside G A t.1.1 (readV t.1.2 0) (readV t.2) δ)
    exact ballInside_syntax hg A (wv (wv (wv (identity n) 1) m) 1) (wc (wc r m) 1) (wv (read_tuple _ m) 1) (read_tuple _ 1 0)
  apply tests.congr;intro x
  constructor
  · intro h r hr;obtain ⟨p,δ,hp,hd⟩:=h r hr
    refine ⟨p,mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨δ,hp,?_⟩)⟩
    intro v hv;obtain ⟨y,yg,yb,av⟩:=hd v ((box_iff hp).mpr hv)
    exact ⟨y,⟨yg,(box_iff hr).mp yb⟩,av⟩
  · intro h r hr;obtain ⟨p,hp⟩:=h r hr
    obtain ⟨δ,dp,bd⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
    refine ⟨p,δ,dp,fun v hv=>?_⟩
    obtain ⟨y,⟨yg,yb⟩,av⟩:=bd ((box_iff dp).mp hv)
    exact ⟨y,yg,(box_iff hr).mpr yb,av⟩
theorem canonical_visible_form {G:Set (Space n)}(hg:Def G)(N:Space n→ₗ[ℝ]Space n)
    (K:Submodule ℝ (Space n))(nk:∀x,N x∈K):Def (canonicalVisible G N K nk):=visible_form hg _
end EAC.ResultI.Phase15
end
