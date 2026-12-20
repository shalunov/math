module

public import SKRealSpectralHeat

@[expose] public section


noncomputable section
open scoped InnerProductSpace ENNReal lp

namespace SK.PhysicalRenewal.Mehl
variable {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Actual spectral heat is symmetric in the true real Hilbert inner product. -/
theorem realSpectralHeat_symmetric (b : HilbertBasis I ℝ E) (ell : I→ℝ)
    {C t : ℝ} (hC : ∀ i,-C≤ell i) (ht : 0≤t) : (realSpectralHeat b ell hC ht).IsSymmetric := by
  intro u v
  change ⟪realSpectralHeat b ell hC ht u,v⟫_ℝ = ⟪u,realSpectralHeat b ell hC ht v⟫_ℝ
  rw [←b.repr.inner_map_map,←b.repr.inner_map_map,lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  rw [Real.inner_apply,Real.inner_apply,realSpectralHeat_repr,realSpectralHeat_repr]
  ring

/-- Exact semigroup addition in the unchanged original energy frame. -/
theorem realSpectralHeat_comp (b : HilbertBasis I ℝ E) (ell : I→ℝ)
    {C t s : ℝ} (hC : ∀i,-C≤ell i) (ht : 0≤t) (hs : 0≤s) :
    (realSpectralHeat b ell hC ht).comp (realSpectralHeat b ell hC hs) =
      realSpectralHeat b ell hC (add_nonneg ht hs) := by
  apply ContinuousLinearMap.ext
  intro x
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [ContinuousLinearMap.comp_apply,realSpectralHeat_repr,realSpectralHeat_repr,realSpectralHeat_repr,
    ←mul_assoc,←Real.exp_add]
  congr 2
  ring

variable [CompleteSpace E]

/-- True half-time split for the actual positive heat, closing the
factorization required by the one-long-gap trace bound. -/
theorem realSpectralHeat_half_split (b : HilbertBasis I ℝ E) (ell : I→ℝ)
    {C t : ℝ} (hC : ∀i,-C≤ell i) (ht : 0≤t) :
    let S := realSpectralHeat b ell hC (show 0≤t/2 by positivity)
    realSpectralHeat b ell hC ht=(ContinuousLinearMap.adjoint S).comp S := by
  let S := realSpectralHeat b ell hC (show 0≤t/2 by positivity)
  change realSpectralHeat b ell hC ht=(ContinuousLinearMap.adjoint S).comp S
  have hsym : ContinuousLinearMap.adjoint S=S :=
    (realSpectralHeat_symmetric b ell hC (show 0≤t/2 by positivity)).clm_adjoint_eq
  rw [hsym]
  have h := (realSpectralHeat_comp b ell hC (show 0≤t/2 by positivity) (show 0≤t/2 by positivity)).symm
  have he : t/2+t/2=t := by ring
  simpa only [he] using h

#print axioms realSpectralHeat_half_split
end SK.PhysicalRenewal.Mehl
