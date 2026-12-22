module
public import ProjectiveDVRLift15
public import WeightedNormalizedParameterSetup15
@[expose] public section
noncomputable section
open Set IsLocalRing
namespace EAC.ResultI.Pivot15.Gauss
open Weighted15
variable {A O:Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    [CommRing O] [IsDomain O] [Algebra ℂ O] [IsDiscreteValuationRing O]
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
theorem normalized_etale {d:ℕ} (φ:A→ₐ[ℂ]O) (inj:Function.Injective φ) (t:A) (ir:Irreducible (φ t))
    (z:Fin d→A) (ind:AlgebraicIndependent ℂ (fun j=>residue O (φ (z j))))
    (bound:∀m (v:Fin m→FractionRing A),AlgebraicIndependent ℂ v→m≤d+1):
    let N:=NormRing ℂ A
    let ι:=normInclude (K:=ℂ) (R:=A)
    ∃θ:N→ₐ[ℂ]ResidueField O, (∀a,θ (ι a)=residue O (φ a)) ∧
      (let Q:=RingHom.ker θ.toRingHom
       letI:Q.IsPrime:=RingHom.ker_isPrime _
       Q∈(Ideal.span {ι t}).minimalPrimes ∧ Q.height=1 ∧ IsDiscreteValuationRing (Localization.AtPrime Q) ∧
       Irreducible (algebraMap _ (Localization.AtPrime Q) (ι t)) ∧ PhysicalEtaleOpen Q (ι∘z) (ι t)):=by
  let N:=NormRing ℂ A;let ι:=normInclude (K:=ℂ) (R:=A)
  obtain ⟨G,gi,eq⟩:=normalize_into φ inj
  let θ: N→ₐ[ℂ]ResidueField O:=(IsScalarTower.toAlgHom ℂ O _).comp G
  have e (a:A):θ (ι a)=residue O (φ a):=congrArg (residue O) (eq a)
  let Q:=RingHom.ker θ.toRingHom
  letI:Q.IsPrime:=RingHom.ker_isPrime _
  have eqQ:Q=(maximalIdeal O).comap G.toRingHom:=
    Ideal.ext (fun x=>by change residue O (G x)=0 ↔ G x∈maximalIdeal O;apply residue_eq_zero_iff)
  have t0:θ (ι t)=0:=(e t).trans ((residue_eq_zero_iff _).mpr ((mem_maximalIdeal _).mpr ir.not_isUnit))
  have zn:ι t≠0:=by intro h;exact ir.ne_zero ((eq t).symm.trans ((congrArg G h).trans (map_zero _)))
  have indN:AlgebraicIndependent ℂ (θ∘(ι∘z)):=by
    change AlgebraicIndependent ℂ (fun j=>θ (ι (z j)));simp_rw [e];exact ind
  have bd (m:ℕ) (v:Fin m→N) (hi:AlgebraicIndependent ℂ v):m≤d+1:=
    bound m _ (hi.map' (f:=(normalizationOver ℂ A).val) Subtype.val_injective)
  obtain ⟨mn,ht⟩:=actual_center θ (ι t) zn t0 (ι∘z) indN bd
  obtain ⟨_,nr,cl⟩:=finite_affine_normalization ℂ A
  letI:IsNoetherianRing N:=nr;letI:IsIntegrallyClosed N:=cl
  letI:IsDiscreteValuationRing (Localization.AtPrime Q):=normalized_local_isDVR _ ht
  have uni:Irreducible (G (ι t)):=eq t ▸ ir
  have irr:Irreducible (algebraMap N (Localization.AtPrime Q) (ι t)):=by
    have H:=order_one_local G (ι t) uni
    have F (J:Ideal N) (p:J.IsPrime) (E:J=(maximalIdeal O).comap G.toRingHom) :
        Irreducible (algebraMap N (Localization.AtPrime J) (ι t)):=by subst J; exact H
    exact F Q inferInstance eqQ
  letI:Algebra.FiniteType ℂ N:=normalized_finiteType
  exact ⟨θ,e,mn,ht,inferInstance,irr,etale_of_center θ Q rfl (ι t) irr t0 (ι∘z) indN bd⟩
end EAC.ResultI.Pivot15.Gauss
end
