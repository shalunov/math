module
public import StrictUnitPhase16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MvPolynomial
namespace EAC.ResultI.Phase15
open Count.HP StrictCone Return14 Toric16 Toric16.General16 Toric16.FiniteAtlas Normal14
variable {d:ℕ} {S:Type} [CommRing S] [IsDomain S] [Algebra ℂ S] [Algebra (BP d) S]
  [IsScalarTower ℂ (BP d) S] [FaithfulSMul (BP d) S]
theorem full_place_section {ι:Type} [Fintype ι] (z:ι→S) (gen:Algebra.adjoin ℂ (range z)=⊤) (alg:∀i,IsAlgebraic (BP d) (z i)):
    ∃D:BP d,D≠0 ∧∀u:Vec d,eval u D≠0→∃g:Vec d→ι→ℂ,AnalyticAt ℂ g u∧
      ∀ᶠ v in 𝓝 u,∃τ:S→ₐ[ℂ]ℂ,overPlace (MvPolynomial.aeval v) τ ∧∀i,τ (z i)=g v i:=by
  obtain ⟨w,m,D,N,C,mon,pos,dn,cover⟩:=Weighted15.algebraic_root_coordinates z gen alg
  refine ⟨D,dn,?_⟩;intro u good
  obtain ⟨t,rt⟩:=IsAlgClosed.exists_root (spec m u) (fun h=>pos.ne' ((mon.natDegree_map _).symm.trans (Polynomial.natDegree_eq_of_degree_eq_some h)))
  obtain ⟨s,an,su,sol,_⟩:=analytic_simple_branch (analytic_height m (u,t)) rt ((spec m u).hasDerivAt _) ((cover u good).2.1 t rt).1
  let g(v:Vec d)(i:ι):=height (N i) (v,s v)/eval v (C i)
  refine ⟨g,AnalyticAt.pi (fun i=>?_),?_⟩
  · have num:AnalyticAt ℂ (fun v:Vec d=>height (N i) (v,s v)) u:=AnalyticAt.comp (g:=height (N i)) (f:=fun v:Vec d=>(v,s v)) (analytic_height (N i) (u,s u)) (show AnalyticAt ℂ (fun v:Vec d=>(v,s v)) u from analyticAt_id.prod an)
    exact num.div (polynomial_analytic _ _) ((cover u good).1 i)
  · filter_upwards [sol,D.continuous_eval.continuousAt.eventually_ne good] with v root ok
    obtain ⟨_,τ,o,eq⟩:=(cover v ok).2.1 _ root
    refine ⟨τ,o,fun i=>?_⟩;change _=height _ (v,s v)/_
    rw [←show τ w=s v from eq];exact ((cover v ok).2.2 τ o).2 i
end EAC.ResultI.Phase15
end
