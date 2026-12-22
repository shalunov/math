module
public import StrictFamilyIncidence14
public import StrictChowDegree14
public import Mathlib.RingTheory.Spectrum.Prime.Chevalley
@[expose] public section
noncomputable section
open Set MvPolynomial Algebra PrimeSpectrum
open scoped Classical
namespace EAC.ResultI.Return14
variable {R T : Type} [CommRing R] [Algebra ℂ R] [CommRing T] [Algebra ℂ T]

theorem basic_places (C : BasicConstructibleSetData R) (τ : R→ₐ[ℂ]ℂ) :
    placePoint τ∈C.toSet ↔ τ C.f≠0 ∧ ∀i,τ (C.g i)=0 := by
  simp only [BasicConstructibleSetData.toSet,mem_sdiff,mem_zeroLocus,range_subset_iff,singleton_subset_iff]
  change ((∀i,τ (C.g i)=0) ∧ ¬τ C.f=0) ↔ _
  tauto

/-- A fixed affine algebraic morphism admits a single finite polynomial test for the
actual complex image over ALL parameter values (including empty and bad fibers). -/
theorem finite_place_description [Algebra.FiniteType ℂ T] [IsNoetherianRing R] (f : R→ₐ[ℂ]T) :
    ∃C : ConstructibleSetData R,∀τ:R→ₐ[ℂ]ℂ,
    (∃ω:T→ₐ[ℂ]ℂ,ω.comp f=τ) ↔ ∃j : C, τ j.val.f≠0 ∧ ∀i,τ (j.val.g i)=0 := by
  letI : Algebra R T:=f.toRingHom.toAlgebra
  letI : IsScalarTower ℂ R T:=IsScalarTower.of_algebraMap_eq (fun x=>(f.commutes x).symm)
  have ft : Algebra.FiniteType R T := .of_restrictScalars_finiteType ℂ R T
  have fp : f.toRingHom.FinitePresentation := RingHom.FinitePresentation.of_finiteType.mp ft
  obtain ⟨C,ec⟩:=exists_constructibleSetData_iff.mpr (isConstructible_range_comap fp)
  refine ⟨C,fun τ=>?_⟩
  rw [←point_in_comap,←ec]
  simp only [ConstructibleSetData.toSet,mem_iUnion,exists_prop,basic_places,Subtype.exists]

theorem morphism_dnf {σ : Type} [Fintype σ] [Algebra.FiniteType ℂ T] (x : σ→T) :
    ∃C : ConstructibleSetData (MvPolynomial σ ℂ),∀u : σ→ℂ,
    (∃ω:T→ₐ[ℂ]ℂ,(fun i=>ω (x i))=u) ↔ ∃j : C,eval u j.val.f≠0 ∧ ∀i,eval u (j.val.g i)=0 := by
  obtain ⟨C,hC⟩:=finite_place_description (aeval x)
  refine ⟨C,fun u=>?_⟩
  apply Iff.trans _ (by simpa only [aeval_eq_eval] using hC (aeval u))
  constructor
  · rintro ⟨ω,h⟩
    refine ⟨ω,?_⟩
    ext i
    simpa only [AlgHom.comp_apply,aeval_X] using congrFun h i
  · rintro ⟨ω,h⟩
    exact ⟨ω,funext fun i=>by simpa only [AlgHom.comp_apply,aeval_X] using DFunLike.congr_fun h (X i)⟩
end EAC.ResultI.Return14
end
