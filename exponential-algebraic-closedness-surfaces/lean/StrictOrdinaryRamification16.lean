module
public import StrictOrdinarySpread16
public import StrictOrdinaryPlaces16
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
namespace EAC.ResultI.StrictCone.OrdLift16
open Weighted15 Normal14
variable {d:ℕ}
set_option maxHeartbeats 950000
set_option linter.style.haveILetI false

/-- An actual (possibly nonreduced) Cartier component with generically
independent projected coordinates admits simultaneous normalized lifts
through EVERY point of one nonempty principal open of its reduction.
All points of every central sheet lie on that specified component. -/
theorem ramified_bank {A B:Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    [CommRing B] [IsDomain B] [Algebra ℂ B] (θ:A→ₐ[ℂ]B) (t:A) (tn:t≠0) (zt:θ t=0)
    (z:Fin d→A) (ind:AlgebraicIndependent ℂ (θ∘z))
    (bd:∀m (v:Fin m→FractionRing A),AlgebraicIndependent ℂ v→m≤d+1):
    ∃c:B,c≠0 ∧ ∃m:ℕ,0<m ∧ ∀σ:B→ₐ[ℂ]ℂ,σ c≠0→
     let b:Vec d:=σ∘θ∘z
     ∃s:Vec (d+1)→A→ℂ,(∀a,AnalyticAt ℂ (fun x=>s x a) (boundaryInclusion d b)) ∧
       (∀a,s (boundaryInclusion d b) a=σ (θ a)) ∧
       ∀ᶠx in 𝓝 (boundaryInclusion d b),∃ω:A→ₐ[ℂ]ℂ,
          (∀a,ω a=s x a) ∧ ω t=x 0^m ∧ (∀i,ω (z i)=x i.succ) ∧
          (x 0=0 → RingHom.ker θ.toRingHom≤RingHom.ker ω.toRingHom):=by
  let N:=NormRing ℂ A
  let ι:=normInclude (K:=ℂ) (R:=A)
  let f:=IsScalarTower.toAlgHom ℂ B (FractionRing B)
  letI : Algebra A N:=ι.toRingHom.toAlgebra
  letI : IsScalarTower ℂ A N:=IsScalarTower.of_algebraMap_eq fun c=>(ι.commutes c).symm
  letI : Algebra.IsIntegral A N:=⟨fun y=>Algebra.IsIntegral.isIntegral (R:=A) (A:=integralClosure A (FractionRing A)) y⟩
  let θ':=f.comp θ
  have fi:Function.Injective f:=IsFractionRing.injective B _
  have ker:RingHom.ker θ'.toRingHom=RingHom.ker θ.toRingHom:=by
    ext a;change f (θ a)=0 ↔ θ a=0;rw [map_eq_zero_iff f fi]
  obtain ⟨Q,qp,dvr,over,g,gq,gi,m,mp,a,b,aq,bq,eq,et⟩:=normalized_clock_parameters θ' t tn
    ((congrArg f zt).trans (map_zero _)) z (ind.map' (f:=f) fi) bd
  letI : Q.IsPrime:=qp
  letI : IsDiscreteValuationRing (Localization.AtPrime Q):=dvr
  letI : IsNoetherianRing N:=(finite_affine_normalization ℂ A).2.1
  have cm:Q.comap (algebraMap A N)=RingHom.ker θ.toRingHom:=over.trans ker
  obtain ⟨p,pq,window⟩:=actual_places Q (ι∘z) (ι t) g a b m mp eq aq bq et
  obtain ⟨q,qq,face⟩:=restrict_face Q g gi
  obtain ⟨c,cn,lifts⟩:=spread_lifts (A:=A) Q (p*q) (qp.mul_notMem pq qq)
  refine ⟨θ c,fun eq=>cn ((congrArg (fun I:Ideal A=>c∈I) cm).mpr eq),m,mp,fun σ good=>?_⟩
  obtain ⟨τ,ov,cut,ok⟩:=lifts (σ.comp θ) good (fun x hx=>by
    have ze:θ x=0:=show x∈RingHom.ker θ.toRingHom from cm ▸ hx
    exact (congrArg σ ze).trans (map_zero _))
  have nz:τ p*τ q≠0:=by simpa only [map_mul] using ok
  obtain ⟨s,an,atτ,valid⟩:=window τ (left_ne_zero_of_mul nz) (cut gq)
  have same:τ∘ι∘z=σ∘θ∘z:=funext fun i=>ov (z i)
  rw [same] at an atτ valid
  refine ⟨fun v a=>s v (ι a),fun a=>an _,fun a=>(atτ _).trans (ov a),?_⟩
  have live:∀ᶠv in 𝓝 (boundaryInclusion d (σ∘θ∘z)),s v q≠0:=
    (an q).continuousAt.eventually_ne ((atτ q).trans_ne (right_ne_zero_of_mul nz))
  filter_upwards [valid,live] with v choose nq
  obtain ⟨η,ag,tm,pr,zero⟩:=choose
  refine ⟨η.comp ι,fun a=>ag _,tm,pr,fun vz x hx=>?_⟩
  exact face η ((ag q).trans_ne nq) (zero vz) (show ι x∈Q from (congrArg (fun I:Ideal A=>x∈I) cm).mpr hx)
end EAC.ResultI.StrictCone.OrdLift16
end
