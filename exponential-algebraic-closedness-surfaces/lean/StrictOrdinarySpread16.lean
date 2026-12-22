module
public import StrictOrdinaryClock16
public import StrictNormalFibres14
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
namespace EAC.ResultI.StrictCone.OrdLift16
open Weighted15 Normal14
variable {A N:Type} [CommRing A] [IsDomain A] [CommRing N] [IsDomain N]
  [Algebra ℂ A] [Algebra ℂ N] [Algebra A N] [IsScalarTower ℂ A N] [Algebra.IsIntegral A N]

/-- Every point on a nonempty principal open of the actual divisor has
a lift avoiding all upstairs exclusions at once. -/
theorem spread_lifts (Q:Ideal N) [Q.IsPrime] (f:N) (nf:f∉Q):
    ∃c:A,c∉Q.comap (algebraMap A N) ∧ ∀σ:A→ₐ[ℂ]ℂ,σ c≠0→
      Q.comap (algebraMap A N)≤RingHom.ker σ.toRingHom →
      ∃τ:N→ₐ[ℂ]ℂ,overPlace σ τ ∧ Q≤RingHom.ker τ.toRingHom ∧ τ f≠0:=by
  let P:=Q.comap (algebraMap A N)
  let R:=A⧸P
  let S:=N⧸Q
  letI:P.IsPrime:=Ideal.comap_isPrime _ _
  have inj:Function.Injective (algebraMap R S):=Ideal.quotientMap_injective
  let y:S:=Ideal.Quotient.mk Q f
  have yn:y≠0:=fun z=>nf (Ideal.Quotient.eq_zero_iff_mem.mp z)
  obtain ⟨v,vn,all⟩:=avoid_above_nonzero (R:=R) y yn
  obtain ⟨c,hc⟩:=Ideal.Quotient.mk_surjective v
  refine ⟨c,fun cc=>vn (hc ▸ Ideal.Quotient.eq_zero_iff_mem.mpr cc),fun σ good kill=>?_⟩
  let σ':R→ₐ[ℂ]ℂ:=Ideal.Quotient.liftₐ P σ kill
  obtain ⟨τ',over⟩:=integral_lift S inj σ'
  let τ:S→ₐ[ℂ]ℂ:={__:=τ',commutes':=fun c=>by change τ' (algebraMap ℂ S c)=_;rw [IsScalarTower.algebraMap_apply ℂ R S,over,σ'.commutes]}
  let τN:=τ.comp (Ideal.Quotient.mkₐ ℂ Q)
  have cov:overPlace σ' τ:=over
  refine ⟨τN,fun x=>over (Ideal.Quotient.mk P x),fun x hx=>?_,all σ' (by rw [←hc];exact good) τ cov⟩
  change τ (Ideal.Quotient.mk Q x)=0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx,map_zero]

/-- On a principal open meeting Q, a zero of the chosen uniformizer lies
on this very Q, not on some other component of the special fibre. -/
theorem restrict_face {N:Type} [CommRing N] [IsDomain N] [Algebra ℂ N] [IsNoetherianRing N]
    (Q:Ideal N) [Q.IsPrime] [IsDiscreteValuationRing (Localization.AtPrime Q)]
    (g:N) (ig:Irreducible (algebraMap N (Localization.AtPrime Q) g)):
    ∃f:N,f∉Q ∧ ∀τ:N→ₐ[ℂ]ℂ,τ f≠0→τ g=0→Q≤RingHom.ker τ.toRingHom:=by
  let D:=Localization.AtPrime Q
  let k:=algebraMap N D
  have inj:Function.Injective k:=IsLocalization.injective D Q.primeCompl_le_nonZeroDivisors
  have div (x:N) (hx:x∈Q):∃c:Q.primeCompl,∃a:N,x*c.val=g*a:=by
    have non:¬IsUnit (k x):=fun u=>(IsLocalization.AtPrime.isUnit_to_map_iff D Q x).mp u hx
    have cut:k x∈IsLocalRing.maximalIdeal D:=(IsLocalRing.mem_maximalIdeal _).mpr non
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp ig] at cut
    obtain ⟨w,wg⟩:=Ideal.mem_span_singleton.mp cut
    obtain ⟨⟨a,c⟩,ac⟩:=IsLocalization.surj Q.primeCompl w
    refine ⟨c,a,inj ?_⟩
    change k (x*c.val)=k (g*a)
    rw [map_mul,map_mul,wg,←ac,mul_assoc]
  obtain ⟨T,sp⟩:=Q.fg_of_isNoetherianRing
  choose c a eq using fun j:T=>div j.val (sp ▸ Ideal.subset_span j.property)
  let f:N:=∏j:T,(c j).val
  have nf:f∉Q:=(Q.primeCompl.prod_mem (fun i _=>(c i).property))
  refine ⟨f,nf,fun τ good zg=>?_⟩
  rw [←sp,Ideal.span_le];intro x hx
  let j:T:=⟨x,hx⟩
  have nu:τ (c j).val≠0:=(Finset.prod_ne_zero_iff.mp (show ∏j:T,τ (c j).val≠0 by simpa [f] using good)) j (Finset.mem_univ _)
  have e:=congrArg τ (eq j);rw [map_mul,map_mul,zg,zero_mul] at e
  exact (mul_eq_zero.mp e).resolve_right nu
end EAC.ResultI.StrictCone.OrdLift16
end
