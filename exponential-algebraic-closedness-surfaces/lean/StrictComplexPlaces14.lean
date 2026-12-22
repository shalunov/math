module
public import StrictIncidenceRays14
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
@[expose] public section
noncomputable section
open Set Algebra MvPolynomial
open scoped Classical
namespace EAC.ResultI.Return14
variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

theorem affine_place_exists (S : Type) [CommRing S] [IsDomain S] [Algebra ℂ S] [Algebra.FiniteType ℂ S] :
    Nonempty (S→ₐ[ℂ]ℂ) := by
  obtain ⟨d,g,inj,int⟩:=exists_integral_inj_algHom_of_fg ℂ S
  letI : Algebra (Normal14.BP d) S:=g.toRingHom.toAlgebra
  letI : Algebra.IsIntegral (Normal14.BP d) S:=⟨int⟩
  let τ : Normal14.BP d→ₐ[ℂ]ℂ:=aeval (fun _=>0)
  obtain ⟨ω,over⟩:=integral_lift S inj τ
  have comm (c : ℂ) : ω (algebraMap ℂ S c)=c := by
    have e:=over (algebraMap ℂ (Normal14.BP d) c)
    change ω (g (algebraMap ℂ _ c))=τ _ at e
    rwa [g.commutes,τ.commutes] at e
  exact ⟨{ω with commutes' := comm}⟩

def placePoint (τ : R→ₐ[ℂ]ℂ) : PrimeSpectrum R :=
  ⟨RingHom.ker τ.toRingHom,RingHom.ker_isPrime _⟩

/-- A complex point in the scheme-theoretic image on spectra is attained by an
actual complex point upstairs; generic nonclosed primes are not substituted for complex points. -/
theorem point_in_comap [Algebra.FiniteType ℂ S] (f : R→ₐ[ℂ]S) (τ : R→ₐ[ℂ]ℂ) :
    placePoint τ ∈ range (PrimeSpectrum.comap f.toRingHom) ↔ ∃ω:S→ₐ[ℂ]ℂ, ω.comp f=τ := by
  constructor
  · rintro ⟨p,over⟩
    let u:=Ideal.Quotient.mkₐ ℂ p.asIdeal
    letI : Algebra.FiniteType ℂ (S⧸p.asIdeal):= .of_surjective u (Ideal.Quotient.mkₐ_surjective _ _)
    obtain ⟨ω⟩:=affine_place_exists (S⧸p.asIdeal)
    refine ⟨ω.comp u,?_⟩
    ext r
    have z : r-algebraMap ℂ R (τ r)∈(placePoint τ).asIdeal := by
      change τ (r-algebraMap ℂ R (τ r))=0
      simp [τ.commutes]
    rw [←over] at z
    have e : u (f (r-algebraMap ℂ R (τ r)))=0 := Ideal.Quotient.eq_zero_iff_mem.mpr z
    have h := congrArg ω e
    simpa [map_sub,f.commutes,u.commutes,ω.commutes,sub_eq_zero] using h
  · rintro ⟨ω,rfl⟩
    exact ⟨placePoint ω,rfl⟩
end EAC.ResultI.Return14
end
