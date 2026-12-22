module
public import ProjectiveBankEquality15
public import WeightedContactPlaces15
public import Mathlib.Algebra.Polynomial.Eval.Degree
@[expose] public section
noncomputable section
open Set Polynomial Algebra
namespace EAC.ResultI.Pivot15.Gauss
open Weighted15 Return14
variable {D B:Type} [CommRing D] [IsDomain D] [Algebra ℂ D] [CommRing B] [Algebra ℂ B]
variable {n:ℕ}
abbrev Upper (D:Type) [CommRing D] [IsDomain D] := FractionRing ((FractionRing D)[X])
def includePoly : D[X]→ₐ[ℂ]Upper D :=
  (IsScalarTower.toAlgHom ℂ (FractionRing D)[X] _).comp (mapAlgHom (IsScalarTower.toAlgHom ℂ D (FractionRing D)))
theorem includePoly_inj : Function.Injective (includePoly (D:=D)) :=
  by
  intro x y eq
  exact map_injective (algebraMap D (FractionRing D)) (IsFractionRing.injective _ _) (IsFractionRing.injective (FractionRing D)[X] (Upper D) eq)
def fieldCoeffs : FractionRing D→ₐ[ℂ]Upper D:=
  (IsScalarTower.toAlgHom ℂ (FractionRing D)[X] _).comp CAlgHom
def time (π:D):Upper D:=includePoly (C π*X)
def clockVar (D:Type) [CommRing D] [IsDomain D] [Algebra ℂ D]:Upper D:=includePoly (X:D[X])
theorem include_C (a:D):includePoly (C a)=fieldCoeffs (algebraMap D (FractionRing D) a):=by
  change algebraMap (FractionRing D)[X] (Upper D) ((C a).map (algebraMap D (FractionRing D)))=_;rw [map_C];rfl

def changeTime (f:B→ₐ[ℂ]FractionRing D) (π:D):B[X]→ₐ[ℂ]Upper D :=
  (IsScalarTower.toAlgHom ℂ (FractionRing D)[X] _).comp
    (((aeval (C (algebraMap D (FractionRing D) π)*X:(FractionRing D)[X])).restrictScalars ℂ).comp (mapAlgHom f))
theorem changeTime_inj (f:B→ₐ[ℂ]FractionRing D) (fi:Function.Injective f) (π:D) (nz:π≠0):Function.Injective (changeTime f π):=by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  have h0:(p.map f.toRingHom).comp (C (algebraMap D (FractionRing D) π)*X)=0:=
    IsFractionRing.injective (FractionRing D)[X] (Upper D) (hp.trans (map_zero _).symm)
  have pn:algebraMap D (FractionRing D) π≠0:=fun e=>nz ((IsFractionRing.injective D _) (e.trans (map_zero _).symm))
  have zz: p.map f.toRingHom=0 :=(Polynomial.comp_C_mul_X_eq_zero_iff (p:=p.map f.toRingHom) (mem_nonZeroDivisors_of_ne_zero pn)).mp h0
  exact map_injective f.toRingHom fi (zz.trans (Polynomial.map_zero _).symm)
theorem changeTime_X (f:B→ₐ[ℂ]FractionRing D) (π:D):changeTime f π X=time π:=by
  change algebraMap (FractionRing D)[X] (Upper D) (aeval (C (algebraMap D (FractionRing D) π)*X:(FractionRing D)[X]) ((X:B[X]).map f.toRingHom))=algebraMap (FractionRing D)[X] (Upper D) ((C π*X).map (algebraMap D (FractionRing D)))
  simp
theorem changeTime_C (f:B→ₐ[ℂ]FractionRing D) (π:D) (v:B):changeTime f π (C v)=fieldCoeffs (f v):=by
  change algebraMap (FractionRing D)[X] (Upper D) (aeval (C (algebraMap D (FractionRing D) π)*X:(FractionRing D)[X]) ((C v).map f.toRingHom))=_
  rw [map_C,aeval_C];rfl

theorem lift_chart {R F J:Type} [CommRing R] [Algebra ℂ R] [Field F] [Algebra ℂ F]
    (g:R→ₐ[ℂ]F) (gi:Function.Injective g) (q:J→R) (v:J→F) (eq:∀j,g (q j)=v j):
    ∃h:ScaledChart ℂ v→ₐ[ℂ]R,Function.Injective h ∧ ∀j,h (chartGen (K:=ℂ) v j)=q j:=by
  have le:ScaledChart ℂ v≤g.range:=Algebra.adjoin_le (by rintro _ ⟨j,rfl⟩;exact ⟨_,eq j⟩)
  let e:=AlgEquiv.ofInjective g gi
  let h:=e.symm.toAlgHom.comp (Subalgebra.inclusion le)
  refine ⟨h,e.symm.injective.comp (Subalgebra.inclusion_injective le),fun j=>?_⟩
  apply e.injective
  change e (e.symm _)=e (q j)
  rw [e.apply_symm_apply];exact Subtype.ext (eq j).symm
end EAC.ResultI.Pivot15.Gauss
end
