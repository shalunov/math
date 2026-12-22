module
public import StrictNormalizedCharts15
public import StrictLogChart15
public import WeightedPolynomialNull15
@[expose] public section
noncomputable section
open Set Filter Topology Metric MvPolynomial Algebra MeasureTheory
namespace EAC.ResultI.Weighted15.Leaf16
open Normal14 StrictCone
variable {d:ℕ} {S:Type}[CommRing S][IsDomain S][Algebra ℂ S][Algebra (BP d) S]
    [IsScalarTower ℂ (BP d) S][FaithfulSMul (BP d) S][Algebra.IsIntegral (BP d) S][Algebra.FiniteType ℂ S]
include d in
theorem countable_base_place {J:Type}[Countable J](h:J→S)(hn:∀j,h j≠0):
    ∃τ:S→ₐ[ℂ]ℂ,∀j,τ (h j)≠0:=by
  classical
  choose D dn a div using fun j=>(IsIntegral.isAlgebraic (Algebra.IsIntegral.isIntegral (R:=BP d) (h j))).exists_nonzero_dvd
    (mem_nonZeroDivisors_iff_ne_zero.mpr (hn j))
  have good:∀ᵐ x:Vec d ∂Measure.pi (fun _:Fin d=>volume),∀j,eval x (D j)≠0:=
    ae_all_iff.mpr (fun j=>generic_polynomial_ae d (fun _=>volume) (D j) (dn j))
  obtain ⟨v,ok⟩:=good.exists
  let ev:=aeval (R:=ℂ) v
  obtain ⟨τ,o⟩:=integral_lift S (FaithfulSMul.algebraMap_injective (BP d) S) ev
  have comm(c:ℂ):τ (algebraMap ℂ S c)=c:=by rw [IsScalarTower.algebraMap_apply ℂ (BP d) S,o];exact ev.commutes c
  refine ⟨{τ with commutes':=comm},?_⟩;intro j zero
  change τ (h j)=0 at zero
  have eq:=congrArg τ (div j)
  rw [o,map_mul,zero,zero_mul] at eq
  exact ok j (by simpa [ev,aeval_eq_eval] using eq)

theorem holomorphic_section {ι:Type}[Fintype ι](z:ι→S)(gen:Algebra.adjoin ℂ (range z)=⊤):
    ∃a:S,a≠0 ∧∀τ:S→ₐ[ℂ]ℂ,τ a≠0→
      ∃(B:Set (Vec d))(η:Vec d→(S→ₐ[ℂ]ℂ)),IsOpen B ∧ IsPreconnected B ∧
        baseValue (d:=d) τ∈B ∧ η (baseValue (d:=d) τ)=τ ∧
        (∀v∈B,overPlace (aeval v) (η v)) ∧∀c:S,AnalyticOnNhd ℂ (fun v=>η v c) B:=by
  classical
  obtain ⟨a,nz,chart⟩:=normalized_analytic_places (d:=d) z
  refine ⟨a,nz,?_⟩;intro τ tn
  obtain ⟨g,an,atU,place⟩:=chart τ tn
  let u:=baseValue (d:=d) τ
  have nearby:=place.and (eventually_all.mpr (fun i=>(an i).eventually_analyticAt))
  obtain ⟨r,rp,ball⟩:=Metric.mem_nhds_iff.mp nearby
  let B:=Metric.ball u r
  have ux:u∈B:=Metric.mem_ball_self rp
  have pl(v)(hv:v∈B):∃ω:S→ₐ[ℂ]ℂ,overPlace (aeval v) ω ∧∀i,ω (z i)=g v i:=(ball hv).1
  let η(v:Vec d):S→ₐ[ℂ]ℂ:=if h:v∈B then (pl v h).choose else τ
  have spec(v)(hv:v∈B):overPlace (aeval v) (η v) ∧∀i,η v (z i)=g v i:=by simpa only [η,dif_pos hv] using (pl v hv).choose_spec
  have eqgen:η u=τ:=by
    apply AlgHom.ext_of_adjoin_eq_top gen
    rintro _ ⟨i,rfl⟩;exact ((spec u ux).2 i).trans (atU i)
  refine ⟨B,η,isOpen_ball,(convex_ball u r).isPreconnected,ux,eqgen,fun v hv=>(spec v hv).1,?_⟩
  have sur:Function.Surjective (aeval (R:=ℂ) z):=by rw [←AlgHom.range_eq_top,←Algebra.adjoin_range_eq_range_aeval,gen]
  intro c;obtain ⟨P,rfl⟩:=sur c
  intro v hv
  apply (analytic_eval_family (fun i=>(ball hv).2 i) P).congr
  filter_upwards [(show IsOpen B from isOpen_ball).mem_nhds hv] with v' hv'
  rw [comp_aeval_apply,aeval_eq_eval]
  exact congrArg (fun f=>eval f P) (funext ((spec v' hv').2)).symm
end EAC.ResultI.Weighted15.Leaf16
end
