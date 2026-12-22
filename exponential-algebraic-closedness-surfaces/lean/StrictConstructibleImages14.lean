module
public import StrictChevalleyPlaces14
public import StrictSpecializePoints14
@[expose] public section
noncomputable section
open Set MvPolynomial Algebra PrimeSpectrum Topology
open scoped Classical
namespace EAC.ResultI.Return14
variable {R T : Type} [CommRing R] [Algebra ℂ R] [CommRing T] [Algebra ℂ T]

/-- Chevalley images commute with passing to actual complex points, including arbitrary
nonvanishing guards in the source (not just closed affine sources). -/
theorem constructible_image_point [Algebra.FiniteType ℂ T] (f : R→ₐ[ℂ]T)
    (Z : Set (PrimeSpectrum T)) (hZ : IsConstructible Z) (τ : R→ₐ[ℂ]ℂ) :
    placePoint τ∈comap f.toRingHom '' Z ↔ ∃ω:T→ₐ[ℂ]ℂ,placePoint ω∈Z ∧ ω.comp f=τ := by
  obtain ⟨C,rfl⟩:=exists_constructibleSetData_iff.mpr hZ
  constructor
  · rintro ⟨p,mem,over⟩
    simp only [ConstructibleSetData.toSet,mem_iUnion,exists_prop] at mem
    obtain ⟨c,hc,hit⟩:=mem
    have zero (i:Fin c.n) : c.g i∈p.asIdeal := hit.1 (mem_range_self i)
    have live : c.f∉p.asIdeal := fun h=>hit.2 (singleton_subset_iff.mpr h)
    let u:=Ideal.Quotient.mkₐ ℂ p.asIdeal
    letI : Algebra.FiniteType ℂ (T⧸p.asIdeal) := .of_surjective u (Ideal.Quotient.mkₐ_surjective _ _)
    obtain ⟨ρ,nρ⟩:=affine_nonzero_place (T⧸p.asIdeal) (u c.f) (fun no=>live (Ideal.Quotient.eq_zero_iff_mem.mp no))
    let ω:=ρ.comp u
    refine ⟨ω,?_,?_⟩
    · simp only [ConstructibleSetData.toSet,mem_iUnion,exists_prop]
      refine ⟨c,hc,(basic_places c ω).mpr ⟨nρ,fun i=>?_⟩⟩
      exact (congrArg ρ (Ideal.Quotient.eq_zero_iff_mem.mpr (zero i))).trans (map_zero _)
    · ext r
      have z : r-algebraMap ℂ R (τ r)∈(placePoint τ).asIdeal := by
        change τ (r-algebraMap ℂ R (τ r))=0; simp [τ.commutes]
      rw [←over] at z
      have e : u (f (r-algebraMap ℂ R (τ r)))=0 := Ideal.Quotient.eq_zero_iff_mem.mpr z
      have h:=congrArg ρ e
      simpa [ω,map_sub,f.commutes,u.commutes,ρ.commutes,sub_eq_zero] using h
  · rintro ⟨ω,mem,rfl⟩
    exact ⟨placePoint ω,mem,rfl⟩

def PlaceConstructible (R : Type) [CommRing R] [Algebra ℂ R] (P : (R→ₐ[ℂ]ℂ)→Prop) :=
    ∃S:Set (PrimeSpectrum R),IsConstructible S ∧ ∀τ,P τ ↔ placePoint τ∈S

theorem PlaceConstructible.not {P : (R→ₐ[ℂ]ℂ)→Prop} (h : PlaceConstructible R P) :
    PlaceConstructible R (fun τ=>¬P τ) := by
  obtain ⟨S,c,e⟩:=h
  exact ⟨Sᶜ,c.compl,fun τ=>not_congr (e τ)⟩

theorem PlaceConstructible.and {P Q : (R→ₐ[ℂ]ℂ)→Prop} (h : PlaceConstructible R P) (k : PlaceConstructible R Q) :
    PlaceConstructible R (fun τ=> P τ ∧ Q τ) := by
  obtain ⟨S,c,e⟩:=h; obtain ⟨U,d,g⟩:=k
  exact ⟨S∩U,c.inter d,fun τ=>and_congr (e τ) (g τ)⟩

theorem PlaceConstructible.image [Algebra.FiniteType ℂ T] [IsNoetherianRing R] {P : (T→ₐ[ℂ]ℂ)→Prop}
    (h : PlaceConstructible T P) (f : R→ₐ[ℂ]T) :
    PlaceConstructible R (fun τ=>∃ω:T→ₐ[ℂ]ℂ,P ω ∧ ω.comp f=τ) := by
  obtain ⟨S,c,e⟩:=h
  letI : Algebra R T:=f.toRingHom.toAlgebra
  letI : IsScalarTower ℂ R T:= IsScalarTower.of_algebraMap_eq (fun x=>(f.commutes x).symm)
  have ft : Algebra.FiniteType R T := .of_restrictScalars_finiteType ℂ R T
  have fp : f.toRingHom.FinitePresentation := RingHom.FinitePresentation.of_finiteType.mp ft
  refine ⟨comap f.toRingHom '' S,isConstructible_comap_image fp c,fun τ=>?_⟩
  rw [constructible_image_point f S c]
  exact exists_congr fun ω=>and_congr_left fun _=>e ω
end EAC.ResultI.Return14
end
