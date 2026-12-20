module

public import SKRealSpectralHeat
public import SKFockDiagonal

@[expose] public section


noncomputable section
open Set Filter
open scoped InnerProductSpace ENNReal lp

namespace SK.PhysicalRenewal.Mehl
variable {I K E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The diagonal of physical time 2t is the squared half-time Hilbert norm,
at every vector of the actual operator. -/
theorem spectral_heat_double_diag (b : HilbertBasis I ℝ E) (ell : I→ℝ)
    {C t : ℝ} (hC : ∀i,-C≤ell i) (ht : 0≤t) (u : E) :
    ⟪u,realSpectralHeat b ell hC (add_nonneg ht ht) u⟫_ℝ =
      ‖realSpectralHeat b ell hC ht u‖^2 := by
  rw [←b.repr.inner_map_map,lp.inner_eq_tsum,realSpectralHeat_norm_sq]
  apply tsum_congr
  intro i
  rw [Real.inner_apply,realSpectralHeat_repr]
  ring

/-- Actual real Gibbs partition equals the literal energy-heat diagonal in
any declared complete Hilbert basis; this is before the independent
comparison with the physical spin calendar. -/
theorem spectral_heat_real_partition (a : HilbertBasis K ℝ E) (b : HilbertBasis I ℝ E)
    (ell : I→ℝ) {C β : ℝ} (hC : ∀i,-C≤ell i) (hβ : 0≤β) :
    (∑' k, ⟪a k,realSpectralHeat b ell hC hβ (a k)⟫_ℝ) = ∑' i, Real.exp (-β*ell i) := by
  let t := β/2
  have ht : 0≤t := by unfold t; positivity
  have hh := realSpectralHeat_basis_mass a b ell hC ht
  unfold hsMass at hh
  have hc := congrArg ENNReal.toReal hh
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top),
    ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)] at hc
  simp only [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal (Real.exp_pos _).le] at hc
  simp_rw [←spectral_heat_double_diag b ell hC ht] at hc
  have htime : t+t=β := by unfold t; ring
  simpa only [htime] using hc

variable {J : Type*}

def originalOccupationBasis : HilbertBasis (SKFock.Index J) ℝ (SKFock.Fock J) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)

@[simp] theorem originalOccupationBasis_at [Fintype J] [DecidableEq J] (q : SKFock.Index J) :
    originalOccupationBasis q=lp.single 2 q 1 := by
  have h := (originalOccupationBasis (J:=J)).repr_symm_single q
  refine h.symm.trans ?_
  exact (LinearIsometryEquiv.refl ℝ (SKFock.Fock J)).apply_symm_apply _

/-- The positive trace in literal original spin/occupation coordinates,
not a truncated or abstract Gaussian partition. -/
theorem original_gibbs_occupation_partition [Fintype J] [DecidableEq J]
    (b : HilbertBasis I ℝ (SKFock.Fock J)) (ell : I→ℝ) {C β : ℝ} (hC : ∀i,-C≤ell i) (hβ : 0≤β) :
    (∑' q : SKFock.Index J,
      ⟪lp.single 2 q (1:ℝ),realSpectralHeat b ell hC hβ (lp.single 2 q 1)⟫_ℝ) =
        ∑' i, Real.exp (-β*ell i) := by
  simpa only [originalOccupationBasis_at] using
    spectral_heat_real_partition originalOccupationBasis b ell hC hβ

#print axioms spectral_heat_double_diag
#print axioms original_gibbs_occupation_partition
end SK.PhysicalRenewal.Mehl
