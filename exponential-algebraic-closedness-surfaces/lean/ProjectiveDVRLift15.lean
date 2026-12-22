module
public import ProjectiveGaussResidues15
public import WeightedCenterEtale15
@[expose] public section
noncomputable section
open Set IsLocalRing
namespace EAC.ResultI.Pivot15.Gauss
open Weighted15
variable {A O:Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
    [CommRing O] [IsDomain O] [Algebra ℂ O] [IsDiscreteValuationRing O]
set_option linter.style.haveILetI false
/-- Integral closure inside the actual function field maps canonically into
a dominating DVR. Integrality in the fraction field forces every value to
lie in O, rather than introducing an unproved power-series expansion. -/
theorem normalize_into (φ:A→ₐ[ℂ]O) (inj:Function.Injective φ):
    ∃g:NormRing ℂ A→ₐ[ℂ]O, Function.Injective g ∧ ∀a,g (normInclude (K:=ℂ) a)=φ a:=by
  let F:=FractionRing O
  let b:=algebraMap O F
  have bi:=IsFractionRing.injective O F
  letI:Algebra A O:=φ.toRingHom.toAlgebra
  let h:A→ₐ[A]F:=Algebra.ofId A F
  have hi:Function.Injective h:=bi.comp inj
  let E:FractionRing A→ₐ[A]F:=IsFractionRing.liftAlgHom hi
  have ea (a:A):E (algebraMap A _ a)=b (φ a):=IsFractionRing.lift_algebraMap hi a
  have pre (u:NormRing ℂ A):∃v:O,b v=E u.val:=(isIntegrallyClosed_iff F).mp inferInstance
    ((u.property.map E).tower_top)
  choose g eq using pre
  let G:NormRing ℂ A→ₐ[ℂ]O:=
    { toFun:=g
      map_one':=bi (by rw [eq,map_one];exact map_one _)
      map_zero':=bi (by rw [eq,map_zero];exact map_zero _)
      map_add':=fun x y=>bi (by rw [eq,map_add,eq,eq];exact map_add _ _ _)
      map_mul':=fun x y=>bi (by rw [eq,map_mul,eq,eq];exact map_mul _ _ _)
      commutes':=fun r=>bi (by rw [eq,←φ.commutes];exact ea (algebraMap ℂ A r))}
  refine ⟨G,fun x y e=>Subtype.ext (E.injective ((eq x).symm.trans ((congrArg b e).trans (eq y)))),?_⟩
  exact fun a=>bi ((eq _).trans (ea a))

theorem order_one_local {R:Type} [CommRing R] [IsDomain R] [Algebra ℂ R] (φ:R→ₐ[ℂ]O)
    (t:R) (ir:Irreducible (φ t)):
    let Q:Ideal R:=(maximalIdeal O).comap φ.toRingHom
    Irreducible (algebraMap R (Localization.AtPrime Q) t):=by
  let Q:Ideal R:=(maximalIdeal O).comap φ.toRingHom
  let S:=Localization.AtPrime Q
  have un (y:Q.primeCompl):IsUnit (φ.toRingHom y):=by
    by_contra h;exact y.property ((mem_maximalIdeal _).mpr h)
  let f:S→+*O:=IsLocalization.lift un
  have eq (r:R):f (algebraMap R S r)=φ r:=IsLocalization.lift_eq un _
  have localf:IsLocalHom f:=by
    refine ⟨fun x hx=>?_⟩
    obtain ⟨⟨a,y⟩,e⟩:=IsLocalization.surj Q.primeCompl x
    have z:=congrArg f e
    change f (x*algebraMap R S (y:R))=f (algebraMap R S a) at z
    rw [map_mul,eq,eq] at z
    have ua:IsUnit (φ a):=z ▸ hx.mul (un y)
    have aq:a∈Q.primeCompl:=fun h=>(mem_maximalIdeal _).mp h ua
    exact isUnit_of_mul_isUnit_left (e ▸ IsLocalization.map_units S (⟨a,aq⟩:Q.primeCompl))
  have irr:Irreducible (f (algebraMap R S t)):=eq t ▸ ir
  exact ⟨fun h=>irr.not_isUnit (h.map f),fun a b e=>((irr.isUnit_or_isUnit (by rw [e,map_mul])).imp
    (isUnit_of_map_unit f a) (isUnit_of_map_unit f b))⟩
end EAC.ResultI.Pivot15.Gauss
end
