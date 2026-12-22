module
public import StrictFunctionTransfer14
public import StrictDenseConstructible14
@[expose] public section
noncomputable section
open Set Algebra Polynomial PrimeSpectrum
open scoped Classical
namespace EAC.ResultI.Return14
variable {R : Type} [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]

theorem descope_row {K E : Type} [Field K] [CharZero K] [Algebra R K] [Field E] [IsAlgClosed E]
    [Algebra ℂ E] [Algebra R E] [Algebra K E] [IsScalarTower R K E] [IsScalarTower ℂ R E]
    (D : BasicConstructibleSetData R[X])
    (func : ∀τ:R→ₐ[ℂ]ℂ,∀z w:ℂ,rowHolds D τ.toRingHom z → rowHolds D τ.toRingHom w → z=w)
    (z:E) (hit : rowHolds D (algebraMap R E) z) :
    ∃t:K,rowHolds D (algebraMap R K) t := by
  have eq (P : R[X]) (u : E) : aeval u (P.map (algebraMap R K))=P.eval₂ (algebraMap R E) u := by
    rw [aeval_def,eval₂_map,←IsScalarTower.algebraMap_eq]
  obtain ⟨t,ht⟩:=unique_root_rational (K:=K) (fun j=>(D.g j).map (algebraMap R K)) (D.f.map (algebraMap R K)) z
    (fun j=>eq _ _ ▸ hit.2 j) (eq _ _ ▸ hit.1) (by
      intro w zero good
      exact row_function_basechange D func w z ⟨eq _ _ ▸ good,fun j=>eq _ _ ▸ zero j⟩ hit)
  have ev (P : R[X]) : algebraMap K E (P.eval₂ (algebraMap R K) t)=P.eval₂ (algebraMap R E) z := by
    rw [hom_eval₂,←IsScalarTower.algebraMap_eq,ht]
  refine ⟨t,fun e=>hit.1 ((ev _).symm.trans (by rw [e,map_zero])),fun j=>?_⟩
  exact (algebraMap K E).injective ((ev _).trans ((hit.2 j).trans (map_zero _).symm))

theorem from_polynomial_place {E : Type} [Field E] [IsAlgClosed E] [Algebra ℂ E]
    (D : BasicConstructibleSetData R[X])
    (func : ∀τ:R→ₐ[ℂ]ℂ,∀z w:ℂ,rowHolds D τ.toRingHom z → rowHolds D τ.toRingHom w → z=w)
    (ϕ : R[X]→ₐ[ℂ]E) (fi : Function.Injective (ϕ.comp (CAlgHom : R→ₐ[ℂ]R[X])))
    (good : ϕ D.f≠0) (van : ∀i,ϕ (D.g i)=0) :
    ∃t : FractionRing R,rowHolds D (algebraMap R (FractionRing R)) t := by
  let K:=FractionRing R
  letI : CharZero K:=charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let f:=ϕ.comp (CAlgHom : R→ₐ[ℂ]R[X])
  letI : Algebra R E:=f.toRingHom.toAlgebra
  letI : IsScalarTower ℂ R E:=IsScalarTower.of_algebraMap_eq (fun c=>(f.commutes c).symm)
  let e:K→ₐ[ℂ]E:=IsFractionRing.liftAlgHom (g:=f) fi
  letI : Algebra K E:=e.toRingHom.toAlgebra
  letI : IsScalarTower R K E:=IsScalarTower.of_algebraMap_eq (fun r=>(IsFractionRing.lift_algebraMap (K:=K) (g:=f.toRingHom) fi r).symm)
  let z:=ϕ X
  have ev (P : R[X]) : P.eval₂ (algebraMap R E) z=ϕ P := by
    have eq : eval₂RingHom (algebraMap R E) z=ϕ.toRingHom := by
      apply Polynomial.ringHom_ext
      · intro c; rw [coe_eval₂RingHom,eval₂_C]; rfl
      · rw [coe_eval₂RingHom,eval₂_X]; rfl
    exact DFunLike.congr_fun eq P
  exact descope_row (K:=K) (E:=E) D func z ⟨ev _ ▸ good,fun i=>ev _ ▸ van i⟩

theorem prime_chart_rational (D : BasicConstructibleSetData R[X])
    (func : ∀τ:R→ₐ[ℂ]ℂ,∀z w:ℂ,rowHolds D τ.toRingHom z → rowHolds D τ.toRingHom w → z=w)
    (p : PrimeSpectrum R[X]) (hit : p∈D.toSet) (dom : comap Polynomial.C p=zeroPrime R) :
    ∃t : FractionRing R,rowHolds D (algebraMap R (FractionRing R)) t := by
  let A:=R[X]⧸p.asIdeal
  let L:=FractionRing A
  let E:=AlgebraicClosure L
  let K:=FractionRing R
  let ϕ : R[X]→ₐ[ℂ]E := (IsScalarTower.toAlgHom ℂ A E).comp (Ideal.Quotient.mkₐ ℂ p.asIdeal)
  let f:=ϕ.comp (CAlgHom : R→ₐ[ℂ]R[X])
  have nz : Function.Injective (algebraMap A E) := by
    rw [IsScalarTower.algebraMap_eq A L E]
    exact (algebraMap L E).injective.comp (IsFractionRing.injective A L)
  have fi : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro r zero
    have mem : Polynomial.C r∈p.asIdeal := Ideal.Quotient.eq_zero_iff_mem.mp (nz (zero.trans (map_zero _).symm))
    have h : r∈(comap Polynomial.C p).asIdeal := mem
    rwa [dom] at h
  have ker (P:R[X]) : ϕ P=0 ↔ P∈p.asIdeal := by
    change algebraMap A E (Ideal.Quotient.mk _ P)=0 ↔ _
    rw [map_eq_zero_iff _ nz,Ideal.Quotient.eq_zero_iff_mem]
  apply from_polynomial_place D func ϕ fi (fun no=>hit.2 (singleton_subset_iff.mpr ((ker _).mp no)))
  exact fun j=>(ker _).mpr (hit.1 (mem_range_self j))
end EAC.ResultI.Return14
end

