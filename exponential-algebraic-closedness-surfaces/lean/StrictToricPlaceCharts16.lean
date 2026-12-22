module
public import StrictMarkedPlaces16
public import StrictActualKummer16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MvPolynomial
namespace EAC.ResultI.Phase15
open Count.HP StrictCone Return14 Toric16 Toric16.General16 Toric16.FiniteAtlas Normal14 Toric16.Kummer
variable {n d:ℕ} {W:Set (Point n)}
theorem poly_alg {K:Type} [Field K] [Algebra ℂ K] [Algebra (BP d) K] [IsScalarTower ℂ (BP d) K]
    (z:Fin n→K) (al:∀i,IsAlgebraic (BP d) (z i)) (P:BP n):IsAlgebraic (BP d) (aeval z P):=by
  induction P using MvPolynomial.induction_on with
  | C c=>rw [aeval_C,IsScalarTower.algebraMap_apply ℂ (BP d) K];exact isAlgebraic_algebraMap _
  | add p q hp hq=>rw [map_add];exact hp.add hq
  | mul_X p i hp=>rw [map_mul,aeval_X];exact hp.mul (al i)

theorem marked_toric_chart (m:Model W d) (B:Rows d n) (dom:Dominant W (fun p=>monMap B p.2))
    (P:BP n) (live:∃p∈W,eval p.2 P≠0):
    ∃a:Vec n,∃D:BP d,D≠0 ∧∀u:Vec d,eval u D≠0→∃g:Vec d→Vec n,AnalyticAt ℂ g u∧
      ∀ᶠ v in 𝓝 u,(a,g v)∈W∧eval (g v) P≠0∧monMap B (g v)=v:=by
  classical
  apply with_generic m.irred
  intro K _ _ _ q hq
  let b:Fin d→K:=fun j=>q (fun p=>monMap B p.2 j)
  have ind:AlgebraicIndependent ℂ b:=indep_of_dominant dom fun _ pf=>q_project m.closed hq B
    (pf.comp (fun (x:Coord d→ℂ) j=>x (.inr j)) (fun _=>Poly.x _))
  let φ:BP d→ₐ[ℂ]K:=aeval b
  let :Algebra (BP d) K:=φ.toRingHom.toAlgebra
  let :IsScalarTower ℂ (BP d) K:=IsScalarTower.of_algebraMap_eq (fun c=>(φ.commutes c).symm)
  let :FaithfulSMul (BP d) K:=(faithfulSMul_iff_algebraMap_injective ..).mpr (algebraicIndependent_iff_injective_aeval.mp ind)
  have central (j):algebraMap (BP d) K (X j)=b j:=aeval_X _ _
  let z:Fin n→K:=fun i=>q (fun p=>p.2 i)
  have alg(i):IsAlgebraic (BP d) (z i):=generic_alg m.closed m.irred m.codim.2 B hq central i
  have zn(i):z i≠0:=by
    intro h;obtain ⟨p,pa⟩:=m.irred.1;exact m.closed.1 _ pa i (hq.2 _ (Poly.x (Sum.inr i:Coord n)) h p pa)
  let H:K:=aeval z P
  have hn:H≠0:=by
    have on:q (fun p=>eval p.2 P)=H:=q_eval q Prod.snd P
    have pf:Poly (fun v:Coord n→ℂ=>eval (fun i=>v (.inr i)) P):=(poly_eval P).comp _ (fun i=>Poly.x _)
    intro h;obtain ⟨p,pa,nz⟩:=live;exact nz (hq.2 _ pf (on.trans h) p pa)
  let vals:Option (Bool×Fin n)→K:=fun i=>i.elim H⁻¹ (fun j=>if j.1 then (z j.2)⁻¹ else z j.2)
  have algs(i):IsAlgebraic (BP d) (vals i):=by
    cases i with
    | none=>exact (poly_alg z alg P).inv
    | some j=>rcases j with ⟨k,i⟩;cases k;exact alg i;exact (alg i).inv
  obtain ⟨T,s,c,sv,cv,D,dn,sel⟩:=marked_places vals algs
  let ξ:Fin n→T:=fun i=>s (some (false,i))
  have xi(i):(ξ i:K)=z i:=sv _
  have product(i):ξ i*s (some (true,i))=1:=Subtype.ext (show (ξ i:K)*(s (some (true,i)):K)=1 by rw [xi,sv];exact mul_inv_cancel₀ (zn i))
  have hp:aeval ξ P*s none=1:=by
    apply Subtype.ext;change T.val (aeval ξ P)*((s none: T):K)=1
    rw [comp_aeval_apply,show (fun i=>T.val (ξ i))=z from funext xi,sv]
    exact mul_inv_cancel₀ hn
  obtain ⟨a,fix⟩:=m.fixed
  refine ⟨a,D,dn,?_⟩;intro u du;obtain ⟨g,an,atg⟩:=sel u du
  let F(v:Vec d)(i:Fin n):=g v (some (false,i))
  refine ⟨F,AnalyticAt.pi (fun i=>(analyticAt_pi_iff.mp an _)),?_⟩
  filter_upwards [atg] with v h
  obtain ⟨τ,bt,st⟩:=h
  have y: (fun i=>τ (ξ i))=F v:=funext (fun i=>st (some (false,i)))
  have tor:Torus (F v):=by
    intro i;have e:=congrArg τ (product i);rw [map_mul,map_one,show τ (ξ i)=F v i from congrFun y i] at e
    exact left_ne_zero_of_mul (e.trans_ne one_ne_zero)
  have xt:(a,F v)∈W:=by
    apply m.closed.2 _ tor;intro f pf van
    let ff(y:Vec n):=f (Sum.elim a y)
    have pp:Poly ff:=pf.comp _ (fun k=>by cases k with | inl j=>exact .c _ | inr j=>exact .x _)
    change ff (F v)=0;rw [←y];apply poly_trace hq Prod.snd T τ ξ xi pp
    intro p pw;have e:=van p pw;unfold coords at e;rw [fix p pw] at e;exact e
  have pl:eval (F v) P≠0:=by
    have e:=congrArg τ hp;rw [map_mul,map_one,comp_aeval_apply,y] at e
    exact left_ne_zero_of_mul (e.trans_ne one_ne_zero)
  refine ⟨xt,pl,funext fun j=>?_⟩
  rw [←y]
  exact (character_place m.closed hq (B j) T τ ξ (c j) xi ((cv j).trans (central j)) (y ▸ tor)).symm.trans (bt j)
end EAC.ResultI.Phase15
end
