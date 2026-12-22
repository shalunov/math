module
public import ProjectivePeakNormalization15
public import WeightedPhysicalWindow15
public import WeightedNormalizedParameterSetup15
public import WeightedBranchCenter15
@[expose] public section
noncomputable section
open Set IsDiscreteValuationRing
open scoped Classical
namespace EAC.ResultI.StrictCone.OrdLift16
open Weighted15
variable {d:ℕ}
set_option linter.style.haveILetI false
set_option maxHeartbeats 700000

/-- Clear the unit from a DVR factorization *inside the original affine
algebra*: both coefficient elements remain nonzero all along a principal
open meeting the divisor. -/
theorem clock_factors {A:Type} [CommRing A] [IsDomain A] (Q:Ideal A) [Q.IsPrime]
    [IsDiscreteValuationRing (Localization.AtPrime Q)] (t:A) (tn:t≠0) (qt:t∈Q):
    ∃g:A,g∈Q ∧ Irreducible (algebraMap A (Localization.AtPrime Q) g) ∧
    ∃m:ℕ,0<m ∧ ∃a b:A,a∉Q ∧ b∉Q ∧ b*t=a*g^m:=by
  let D:=Localization.AtPrime Q
  let f:=algebraMap A D
  have fi:Function.Injective f:=IsLocalization.injective D Q.primeCompl_le_nonZeroDivisors
  obtain ⟨π,irr⟩:=IsDiscreteValuationRing.exists_irreducible D
  obtain ⟨⟨g,e⟩,ge⟩:=IsLocalization.surj Q.primeCompl π
  have eu:IsUnit (f e.val):=IsLocalization.map_units D e
  have gi:Irreducible (f g):=ge ▸ ((irreducible_mul_isUnit eu).mpr irr)
  have gq:g∈Q:=by by_contra ng;exact gi.not_isUnit (IsLocalization.map_units D (⟨g,ng⟩:Q.primeCompl))
  have fn:f t≠0:=fun z=>tn (fi (z.trans (map_zero _).symm))
  obtain ⟨m,u,eq⟩:=IsDiscreteValuationRing.eq_unit_mul_pow_irreducible fn gi
  have mp:0<m:=by
    by_contra! le
    have z:m=0:=Nat.eq_zero_of_le_zero le
    rw [z,pow_zero,mul_one] at eq
    have un:IsUnit (f t):=eq ▸ u.isUnit
    exact (IsLocalization.AtPrime.isUnit_to_map_iff D Q t).mp un qt
  obtain ⟨⟨a,b⟩,ab⟩:=IsLocalization.surj Q.primeCompl (u:D)
  have au:IsUnit (f a):=ab ▸ u.isUnit.mul (IsLocalization.map_units D b)
  refine ⟨g,gq,gi,m,mp,a,b.val,(IsLocalization.AtPrime.isUnit_to_map_iff D Q a).mp au,b.property,fi ?_⟩
  change f (b.val*t)=f (a*g^m)
  rw [map_mul,map_mul,map_pow,eq,←ab];ring

/-- Actual generic étale parameters with the *original* possibly ramified
clock, not an assumption that the Cartier fibre is reduced. -/
theorem normalized_clock_parameters {A L:Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] [Field L] [Algebra ℂ L] (θ:A→ₐ[ℂ]L) (t:A) (tn:t≠0)
    (zt:θ t=0) (z:Fin d→A) (ind:AlgebraicIndependent ℂ (θ∘z))
    (bd:∀m (v:Fin m→FractionRing A),AlgebraicIndependent ℂ v→m≤d+1):
    let N:=NormRing ℂ A
    let ι:=normInclude (K:=ℂ) (R:=A)
    ∃Q:Ideal N, ∃hp:Q.IsPrime,∃_dvr:IsDiscreteValuationRing (Localization.AtPrime Q),Q.comap ι.toRingHom=RingHom.ker θ.toRingHom ∧
      ∃g:N,g∈Q ∧ Irreducible (algebraMap N (Localization.AtPrime Q) g) ∧ ∃m:ℕ,0<m ∧ ∃a b:N,a∉Q ∧ b∉Q ∧ b*ι t=a*g^m ∧ PhysicalEtaleOpen Q (ι∘z) g:=by
  let N:=NormRing ℂ A
  let ι:=normInclude (K:=ℂ) (R:=A)
  let P:=RingHom.ker θ.toRingHom
  letI : P.IsPrime:=RingHom.ker_isPrime _
  let f:=IsScalarTower.toAlgHom ℂ A (FractionRing A)
  have ba (m) (v:Fin m→A) (hi:AlgebraicIndependent ℂ v):m≤d+1:=
    bd m (f∘v) (hi.map' (f:=f) (IsFractionRing.injective A _))
  obtain ⟨pr,ht⟩:=actual_center θ t tn zt z ind ba
  obtain ⟨Q,qp,over,_,_,dvr⟩:=Pivot15.normalized_peak t tn P pr
  change Ideal N at Q
  letI : Q.IsPrime:=qp
  letI : IsDiscreteValuationRing (Localization.AtPrime Q):=dvr
  letI : Algebra.FiniteType ℂ N:=normalized_finiteType
  have cm:Q.comap ι.toRingHom=P:=over
  have qt:ι t∈Q:=show t∈Q.comap ι.toRingHom from cm ▸ zt
  have nn:ι t≠0:=fun e=>tn ((IsFractionRing.injective A _) ((congrArg Subtype.val e).trans (map_zero _).symm))
  obtain ⟨g,gq,gi,m,mp,a,b,aq,bq,fac⟩:=clock_factors Q (ι t) nn qt
  let ψ:=IsScalarTower.toAlgHom ℂ N Q.ResidueField
  have ker:RingHom.ker ψ.toRingHom=Q:=by ext y;exact Ideal.algebraMap_residueField_eq_zero
  have ki:RingHom.ker (ψ.comp ι).toRingHom=RingHom.ker θ.toRingHom:=by
    change (RingHom.ker ψ.toRingHom).comap ι.toRingHom=_; rw [ker];exact cm
  have indep:AlgebraicIndependent ℂ (ψ∘(ι∘z)):=by
    apply algebraicIndependent_iff.mpr
    intro p ep
    have ep':(ψ.comp ι) (MvPolynomial.aeval z p)=0:=by
      convert ep using 1;exact MvPolynomial.comp_aeval_apply z (ψ.comp ι) p
    have zero:θ (MvPolynomial.aeval z p)=0:=show _∈RingHom.ker θ.toRingHom from ki ▸ ep'
    exact algebraicIndependent_iff.mp ind p ((MvPolynomial.comp_aeval_apply z θ p).symm.trans zero)
  refine ⟨Q,qp,dvr,cm,g,gq,gi,m,mp,a,b,aq,bq,fac,etale_of_center ψ Q ker g gi gq _ indep ?_⟩
  intro m v h
  exact bd m _ (h.map' (f:=(normalizationOver ℂ A).val) Subtype.val_injective)
end EAC.ResultI.StrictCone.OrdLift16
end
