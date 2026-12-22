module
public import WeightedTransverseResidue15
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
@[expose] public section
noncomputable section
set_option linter.style.haveILetI false
open Set Polynomial
namespace EAC.ResultI.Weighted15

theorem transverse_poly_inj {C A L:Type} [CommRing C] [CommRing A] [IsDomain A] [CommRing L]
    (f:C→+*A) (h:A→+*L) (hi:Function.Injective (h.comp f))
    (t:A) (nz:t≠0) (ht:h t=0) : Function.Injective (eval₂RingHom f t) := by
  rw [injective_iff_map_eq_zero]
  intro p
  have r (q:C[X]) : h (eval₂RingHom f t q)=(h.comp f) (q.coeff 0):=by
    change h (q.eval₂ f t)=_
    rw [Polynomial.hom_eval₂,ht,Polynomial.eval₂_at_zero]
  induction p using Polynomial.recOnHorner with
  | M0 => simp
  | MC p a hz ha ih =>
    intro bad
    have hh:=r (p+Polynomial.C a)
    rw [bad,map_zero] at hh
    have : (p+Polynomial.C a).coeff 0=0:=hi (hh.symm.trans (map_zero _).symm)
    simp [hz,ha] at this
  | MX p hn ih =>
    intro he
    rw [map_mul,show eval₂RingHom f t X=t from Polynomial.eval₂_X ..] at he
    rw [ih ((mul_eq_zero.mp he).resolve_right nz),zero_mul]

theorem transverse_poly_under {C A:Type} [CommRing C] [CommRing A]
    (f:C→+*A) (Q:Ideal A) [Q.IsPrime] (t:A) (ht:t∈Q)
    (hi:Function.Injective ((algebraMap A Q.ResidueField).comp f)) :
    Ideal.comap (eval₂RingHom f t) Q=Ideal.span {X} := by
  ext p
  rw [Ideal.mem_comap,Ideal.mem_span_singleton,Polynomial.X_dvd_iff,←Ideal.algebraMap_residueField_eq_zero]
  change algebraMap A Q.ResidueField (p.eval₂ f t)=0 ↔ _
  rw [Polynomial.hom_eval₂,Ideal.algebraMap_residueField_eq_zero.mpr ht,Polynomial.eval₂_at_zero]
  exact (map_eq_zero_iff _ hi)

theorem principal_base_dedekind {B:Type} [CommRing B] [IsDomain B] [IsNoetherianRing B]
    (p:Ideal B) [p.IsPrime] (x:B) (gen:p=Ideal.span {x}) :
    IsDedekindDomain (Localization.AtPrime p) := by
  apply ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain
    (Localization.AtPrime p)).out 5 3).mp
  rw [←IsLocalization.AtPrime.map_eq_maximalIdeal p (Localization.AtPrime p)]
  let v:=algebraMap B (Localization.AtPrime p)
  change (p.map v).IsPrincipal
  have eq:=congrArg (Ideal.map v) gen
  rw [eq, Ideal.map_span,Set.image_singleton]
  infer_instance

end EAC.ResultI.Weighted15
end
