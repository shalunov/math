module
public import WeightedParameterAlgebra15
@[expose] public section
noncomputable section
set_option linter.style.haveILetI false
attribute [local instance] Localization.AtPrime.algebraOfLiesOver
open Set Polynomial Algebra
namespace EAC.ResultI.Weighted15

abbrev ParameterRing (d:ℕ):=Polynomial (MvPolynomial (Fin d) ℂ)

def parameterMap {A:Type} [CommRing A] [Algebra ℂ A] {d:ℕ} (z:Fin d→A) (t:A) :
    ParameterRing d →ₐ[ℂ] A where
  __:=eval₂RingHom (MvPolynomial.aeval z).toRingHom t
  commutes' c:=by
    rw [Polynomial.algebraMap_apply];exact (Polynomial.eval₂_C ..).trans ((MvPolynomial.aeval z).commutes c)

/-- Total, simultaneous physical time and true residue coordinates: smooth
transverse parameters on a principal neighbourhood of the generic divisor.
Flatness, separability, and all parameter independence in the generic total
field are conclusions of the physical input, not extra hypotheses. -/
theorem etale_over_parameters {A:Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] (Q:Ideal A) [Q.IsPrime]
    [IsDiscreteValuationRing (Localization.AtPrime Q)] (t:A)
    (ord:Irreducible (algebraMap A (Localization.AtPrime Q) t)) (ht:t∈Q)
    {d:ℕ} (z:Fin d→A)
    (h:AlgebraicIndependent ℂ (fun i=>algebraMap A Q.ResidueField (z i)))
    (bd:∀m (x:Fin m→A),AlgebraicIndependent ℂ x→m≤d+1) :
    letI := (parameterMap z t).toRingHom.toAlgebra
    ∃f:A,f∉Q ∧ Algebra.Etale (ParameterRing d) (Localization.Away f) := by
  let C₀:=MvPolynomial (Fin d) ℂ
  let B:=ParameterRing d
  let F:=parameterMap z t
  letI := F.toRingHom.toAlgebra
  letI : IsScalarTower ℂ B A:=IsScalarTower.of_algebraMap_eq fun c=>(F.commutes c).symm
  letI : Algebra.FiniteType B A:=Algebra.FiniteType.of_restrictScalars_finiteType ℂ B A
  letI : Algebra.FinitePresentation B A:=Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let p:=Q.under B
  let π:=IsScalarTower.toAlgHom ℂ A Q.ResidueField
  let f:=MvPolynomial.aeval (R:=ℂ) z
  have hi:Function.Injective (π.toRingHom.comp f.toRingHom):=by
    have e:π.comp f=MvPolynomial.aeval (π∘z):=by ext; simp [f]
    exact (show Function.Injective (π.comp f) from e ▸ (algebraicIndependent_iff_injective_aeval.mp h))
  have t0:t≠0:=fun e=>ord.ne_zero (by rw [e,map_zero])
  have inj:Function.Injective (algebraMap B A):=transverse_poly_inj f.toRingHom π.toRingHom hi t t0
    (Ideal.algebraMap_residueField_eq_zero.mpr ht)
  have gen:p=Ideal.span {Polynomial.X}:=transverse_poly_under f.toRingHom Q t ht hi
  letI : IsDedekindDomain (Localization.AtPrime p):=principal_base_dedekind p X gen
  let xi:Fin d→p.ResidueField:=fun i=>algebraMap B p.ResidueField (Polynomial.C (MvPolynomial.X i))
  have agree (i:Fin d):algebraMap p.ResidueField Q.ResidueField (xi i)=π (z i):=by
    dsimp only [xi]
    rw [← IsScalarTower.algebraMap_apply B p.ResidueField Q.ResidueField,
      IsScalarTower.algebraMap_apply B A Q.ResidueField]
    change algebraMap A Q.ResidueField (Polynomial.eval₂ f.toRingHom t (Polynomial.C (MvPolynomial.X i)))=_
    rw [Polynomial.eval₂_C];simp [f,π]
  have ih:AlgebraicIndependent ℂ xi:=
    AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom ℂ p.ResidueField Q.ResidueField)
      (by simp only [Function.comp_def,IsScalarTower.toAlgHom_apply,agree];exact h)
  have sep:=sep_of_dimension xi ih (cut_residue_degree Q t t0 ht bd)
  have trans: Irreducible (algebraMap B (Localization.AtPrime Q) X):=by
    rw [IsScalarTower.algebraMap_apply B A (Localization.AtPrime Q)]
    change Irreducible (algebraMap A _ ((eval₂RingHom f.toRingHom t) X))
    rw [show ((eval₂RingHom f.toRingHom t) X)=t from eval₂_X ..];exact ord
  letI : Algebra.IsUnramifiedAt B Q:=total_unramified_at Q X gen sep trans
  exact spread_total_etale inj Q
end EAC.ResultI.Weighted15
end
