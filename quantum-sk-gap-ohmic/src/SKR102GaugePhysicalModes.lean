module

public import SKR102PhysicalMarkedGenerator
public import SKOriginalDiagonalHeatMatch
public import SKRealSpectralStrong

@[expose] public section


noncomputable section
open Micro
open scoped InnerProductSpace lp
namespace SK.PhysicalRenewal.Mehl

variable {n : ℕ} {J : Type*} [Fintype J]

/-- Literal conjugate full generator, as a linear map on the actual
shared maximal domain. -/
def r102GaugedPhysicalDomainMap (Ω g : J→ℝ) (site : J→Fin n)
    (E : Cube n→ℝ) (v : Cube n) (h Γ : ℝ) :
    (r102OriginalUnperturbedSlabD Ω g site E).domain →ₗ[ℝ] R102SpinBath n J :=
  ((r102FilmGaugeOp v h).toLinearMap.comp
    ((r102OriginalTransverseInsertion Γ).toLinearMap.comp
      ((r102FilmGaugeOp v (-h)).toLinearMap.comp
        (r102OriginalUnperturbedSlabD Ω g site E).domain.subtype))) -
    (r102OriginalUnperturbedSlabD Ω g site E).toFun

theorem r102_gauged_physical_domain_map_at (Ω g : J→ℝ) (site : J→Fin n)
    (E : Cube n→ℝ) (v : Cube n) (h Γ : ℝ)
    (u : (r102OriginalUnperturbedSlabD Ω g site E).domain) :
    r102GaugedPhysicalDomainMap Ω g site E v h Γ u =
      r102MarkedTwistedGenerator Ω g site E v h Γ u := rfl

/-- A genuine coupled eigenvector in the shared physical domain
becomes an exact eigenvector of the conjugate generator. -/
theorem r102_gauged_physical_mode (Ω g : J→ℝ) (site : J→Fin n)
    (E : Cube n→ℝ) (v : Cube n) (h Γ ell : ℝ)
    (u : (r102OriginalUnperturbedSlabD Ω g site E).domain)
    (he : r102OriginalUnperturbedSlabD Ω g site E u -
      r102OriginalTransverseInsertion Γ (u:R102SpinBath n J)=ell • (u:R102SpinBath n J)) :
    ∃ z : (r102OriginalUnperturbedSlabD Ω g site E).domain,
      (z:R102SpinBath n J)=r102FilmGaugeOp v h (u:R102SpinBath n J) ∧
      r102GaugedPhysicalDomainMap Ω g site E v h Γ z = (-ell) • (z:R102SpinBath n J) := by
  obtain ⟨z,hz,_⟩ := r102_film_gauge_unperturbed_graph Ω g site E v h u
  refine ⟨z,hz,?_⟩
  obtain ⟨u₀,h₀,l⟩ := r102_marked_twisted_generator_exact Ω g site E v h Γ z
  have hu₀ : u₀=u := by
    apply Subtype.ext
    rw [h₀,hz]
    simpa only [neg_neg] using r102_film_gauge_cancel v (-h) (u:R102SpinBath n J)
  rw [r102_gauged_physical_domain_map_at,l,hu₀,←neg_sub,he,map_neg,
    map_smul,neg_smul,hz]

omit [Fintype J] in
/-- The actual two positive-time heat operators leave the same finite
gauged eigenspaces invariant; this pointwise mode lemma is on the
untruncated physical coefficients. -/
theorem r102_gauged_physical_heat_mode {I : Type} [DecidableEq I]
    (b : HilbertBasis I ℝ (R102SpinBath n J)) (e : I→ℝ) {C t : ℝ}
    (lo : ∀ i,-C≤e i) (ht : 0≤t) (v : Cube n) (h : ℝ) (i : I) :
    r102FilmGaugeOp v h
      (spectralOrbit b e lo t (r102FilmGaugeOp v (-h) (r102FilmGaugeOp v h (b i)))) =
      Real.exp (-t*e i) • r102FilmGaugeOp v h (b i) := by
  have hG : r102FilmGaugeOp v (-h) (r102FilmGaugeOp v h (b i))=b i := by
    simpa only [neg_neg] using r102_film_gauge_cancel v (-h) (b i)
  rw [hG]
  change r102FilmGaugeOp v h (realSpectralHeat b e lo (le_max_right t 0) (b i))=_
  rw [realSpectralHeat_mode,max_eq_left ht,map_smul]

end SK.PhysicalRenewal.Mehl
#print axioms SK.PhysicalRenewal.Mehl.r102_gauged_physical_mode
#print axioms SK.PhysicalRenewal.Mehl.r102_gauged_physical_heat_mode
