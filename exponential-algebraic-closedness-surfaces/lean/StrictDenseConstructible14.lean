module
public import StrictConstructibleImages14
@[expose] public section
noncomputable section
open Set Algebra PrimeSpectrum Topology
open scoped Classical
namespace EAC.ResultI.Return14
variable {R : Type} [CommRing R] [IsDomain R] [Algebra ℂ R]

def zeroPrime (R : Type) [CommRing R] [IsDomain R] : PrimeSpectrum R := ⟨⊥,inferInstance⟩

/-- A constructible family of complex closed points that meets every principal open
contains the scheme generic point. This is false without the constructible hypothesis. -/
theorem generic_of_dense {Z : Set (PrimeSpectrum R)} (construct : IsConstructible Z)
    (dense : ∀r:R,r≠0 → ∃τ:R→ₐ[ℂ]ℂ,τ r≠0 ∧ placePoint τ∈Z) : zeroPrime R∈Z := by
  by_contra no
  obtain ⟨C,hC⟩:=exists_constructibleSetData_iff.mpr construct.compl
  have here : zeroPrime R∈C.toSet := hC ▸ no
  simp only [ConstructibleSetData.toSet,mem_iUnion,exists_prop] at here
  obtain ⟨c,mem,h⟩:=here
  have nf : c.f≠0 := fun e=>h.2 (singleton_subset_iff.mpr (show c.f∈(zeroPrime R).asIdeal from e))
  have zero (j : Fin c.n) : c.g j=0 := h.1 (mem_range_self j)
  obtain ⟨τ,live,inside⟩:=dense c.f nf
  have reject : placePoint τ∈C.toSet := by
    exact Set.mem_iUnion.mpr ⟨c,Set.mem_iUnion.mpr ⟨mem,(basic_places c τ).mpr ⟨live,fun i=>by rw [zero,map_zero]⟩⟩⟩
  exact (hC ▸ reject) inside

/-- Every constructible subset containing the generic point includes an entire nonempty primitive
open of actual complex points, not just a sequence of good fibers. -/
theorem principal_of_generic {Z : Set (PrimeSpectrum R)} (construct : IsConstructible Z)
    (generic : zeroPrime R∈Z) :
    ∃r:R,r≠0 ∧ ∀τ:R→ₐ[ℂ]ℂ, τ r≠0 → placePoint τ∈Z := by
  obtain ⟨C,rfl⟩:=exists_constructibleSetData_iff.mpr construct
  simp only [ConstructibleSetData.toSet,mem_iUnion,exists_prop] at generic ⊢
  obtain ⟨c,mem,h⟩:=generic
  have nf : c.f≠0 := fun e=>h.2 (singleton_subset_iff.mpr (show c.f∈(zeroPrime R).asIdeal from e))
  have zero (j : Fin c.n) : c.g j=0 := h.1 (mem_range_self j)
  exact ⟨c.f,nf,fun τ live=>⟨c,mem,(basic_places c τ).mpr ⟨live,fun i=>by rw [zero,map_zero]⟩⟩⟩
end EAC.ResultI.Return14
end
