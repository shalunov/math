module
public import StrictTracePositive16
public import WeightedAffineAtlas15
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.Trace16
open Normal14 Return14 MvPolynomial Weighted15
variable {d n:ℕ}
structure Presentation (S:Set (Vec n)) (d:ℕ) where
  base:Fin d→BP n
  primitive:BP n
  p:Polynomial (BP d)
  mon:p.Monic
  degree:0<p.natDegree
  L:BP d
  live:L≠0
  Z:Marking d n
  full:∀x:Vec d,eval x L≠0→∀z,(spec p x).eval z=0→
    (spec p x).derivative.eval z≠0 ∧ (∀i,AnalyticAt ℂ (Z i) (x,z) ∧ Z i (x,z)≠0) ∧
    let t:Vec n:=fun i=>Z i (x,z)
    t∈S ∧ (fun i=>eval t (base i))=x ∧ eval t primitive=z
  back:∀t∈S,let x:Vec d:=fun i=>eval t (base i)
             let z:=eval t primitive
             eval x L≠0→(spec p x).eval z=0 ∧ ∀i,Z i (x,z)=t i
  dominate:Dominant S (fun t i=>eval t (base i))

theorem presentation_of_normalization (S:Set (Vec n)) (prime:ClosedPrime S)
    (tor:∃x∈S,Torus x) (lo:AtLeast S id d) (hi:¬AtLeast S id (d+1)):
    Nonempty (Presentation S d):=by
  classical
  let _ :(coordIdeal S).IsPrime:=coordPrime S prime
  obtain ⟨a,b,bi,int⟩:=exists_integral_inj_algHom_of_fg ℂ (CoordRing S)
  let _ :Algebra (BP a) (CoordRing S):=b.toRingHom.toAlgebra
  let _ :IsScalarTower ℂ (BP a) (CoordRing S):=IsScalarTower.of_algebraMap_eq fun z=>(b.commutes z).symm
  let _ :FaithfulSMul (BP a) (CoordRing S):=(faithfulSMul_iff_algebraMap_injective ..).mpr bi
  let _ :Algebra.IsIntegral (BP a) (CoordRing S):=⟨int⟩
  have ad:a=d:=by
    obtain ⟨v,vb⟩:=exists_isTranscendenceBasis ℂ (BP a)
    have eq:=vb.cardinalMk_eq_trdeg.symm.trans (vb.algebraMap_comp (A:=CoordRing S)).cardinalMk_eq_trdeg
    simpa [BP,affine_chart_dimension prime lo hi] using eq
  subst d
  let _ : Algebra.FiniteType (BP a) (CoordRing S):=.of_restrictScalars_finiteType ℂ _ _
  let _ : Module.Finite (BP a) (CoordRing S):=Algebra.IsIntegral.finite
  choose B Beq using fun i:Fin a=>Ideal.Quotient.mk_surjective (b (X i))
  let π (t:Vec n) (i:Fin a):=eval t (B i)
  have pb (τ:CoordRing S→ₐ[ℂ]ℂ):baseValue (d:=a) τ=π (fun k=>τ (variableAt S k)):=by
    funext i;exact (congrArg τ (Beq i).symm).trans (affine_place_eval τ (B i))
  have xp (t:Vec n) (ts:t∈S):baseValue (d:=a) (atPoint S t ts)=π t:=by rw [pb];simp only [atPoint_var]
  obtain ⟨w,coord⟩:=primitive_coordinate_form (R:=BP a) (S:=CoordRing S)
  obtain ⟨T,tdef⟩:=Ideal.Quotient.mk_surjective w
  choose c cn num rel using fun i=>coord (variableAt S i)
  let p:=minpoly (BP a) w
  let der0:=aeval w p.derivative
  obtain ⟨v0,vs,vt⟩:=tor
  have vn(i:Fin n):variableAt S i≠0:=by
    intro e;apply vt i
    have h:=congrArg (atPoint S v0 vs) e;simpa only [atPoint_var,map_zero] using h
  obtain ⟨H,hn,avoid⟩:=avoid_above_nonzero (R:=BP a) (der0*∏i,variableAt S i)
    (mul_ne_zero (primitive_minpoly_simple w) (Finset.prod_ne_zero_iff.mpr fun i _=>vn i))
  let L:=H*∏i,c i
  let Z:Marking a n:=fun i xt=>height (num i) xt/eval xt.1 (c i)
  let τval (τ:CoordRing S→ₐ[ℂ]ℂ) (i:Fin n):=τ (variableAt S i)
  have value {x:Vec a} (τ:CoordRing S→ₐ[ℂ]ℂ) (o:overPlace (MvPolynomial.aeval x) τ) (nz:∀i,eval x (c i)≠0)
      (i:Fin n):τval τ i=Z i (x,τ w):=by
    apply (eq_div_iff (nz i)).mpr
    have hh:=congrArg τ (rel i)
    rw [map_mul,o,height_place o] at hh;exact (mul_comm ..).trans hh
  have both {x:Vec a} (g:eval x L≠0):eval x H≠0 ∧ ∀i,eval x (c i)≠0:=by
    simp only [L,map_mul,map_prod] at g
    exact ⟨left_ne_zero_of_mul g,fun i=>Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul g) i (Finset.mem_univ _)⟩
  refine ⟨⟨B,T,p,minpoly.monic (Algebra.IsIntegral.isIntegral w),minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral w),L,
    mul_ne_zero hn (Finset.prod_ne_zero_iff.mpr fun i _=>cn i),Z,?_,?_,?_⟩⟩
  · intro x good z root
    obtain ⟨τ,o,e⟩:=lift_minroot w (MvPolynomial.aeval x) z ((Polynomial.eval₂_eq_eval_map _).trans root)
    have ne:=avoid (MvPolynomial.aeval x) (both good).1 τ o
    rw [map_mul,map_prod] at ne
    have tn:=Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ne)
    have eq (i):τval τ i=Z i (x,z):=e ▸ value τ o (both good).2 i
    have same:τval τ=(fun i=>Z i (x,z)):=funext eq
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [spec,derivative_map,←e];intro zero
      exact (left_ne_zero_of_mul ne) ((height_place o p.derivative w).trans zero)
    · intro i;refine ⟨(analytic_height (num i) _).div (AnalyticAt.comp (f:=Prod.fst) (g:=fun x=>eval x (c i)) (polynomial_analytic (c i) x) (analyticAt_fst (p:=(x,z)))) ((both good).2 i),?_⟩
      rw [←eq];exact tn i (Finset.mem_univ _)
    · rw [←same];exact affine_place_actual prime τ
    · change π _=x;rw [←same,←pb]
      exact funext fun j=>(o (X j)).trans (aeval_X x j)
    · rw [←same,←affine_place_eval τ T,tdef];exact e
  · intro t ts
    dsimp only
    intro good
    let τ:=atPoint S t ts
    have o:overPlace (MvPolynomial.aeval (π t)) τ:=(xp t ts) ▸ over_baseValue (d:=a) τ
    have tw:τ w=eval t T:=by rw [←tdef];rfl
    refine ⟨?_,fun i=>?_⟩
    · rw [←tw];exact (height_place o p w).symm.trans ((congrArg τ (minpoly.aeval (BP a) w)).trans (map_zero _))
    · rw [←tw,←value τ o (both good).2];exact atPoint_var .. 
  · intro f pf van y
    obtain ⟨Q,q⟩:=as_polynomial pf
    have zero:b Q=0:=by
      apply points_separate;intro t ts
      have o:=over_baseValue (d:=a) (atPoint S t ts) Q
      rw [xp] at o
      exact o.trans ((q _).symm.trans (van t ts))
    rw [←map_zero b] at zero;rw [q,bi zero,map_zero]
end EAC.ResultI.StrictCone.Trace16
end
