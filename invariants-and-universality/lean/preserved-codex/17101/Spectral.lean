import Linear
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
## Obtaining a separating representation from a compact symmetric operator

A vector orthogonal to the kernel has no zero-eigenvalue component. If a group
element moves it, the spectral theorem gives a nonzero eigenvalue on whose
finite-dimensional eigenspace the element acts nontrivially.
-/
namespace IU17101

open Module.End
open scoped InnerProductSpace

/-- Restrict an isometric action to a finite-dimensional invariant subspace.
Continuity on each vector suffices for continuity in the operator norm here. -/
theorem separates_on_subspace (G : MG) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : G →* (E →L[ℝ] E)) (hiso : ∀ g y, ‖ρ g y‖ = ‖y‖)
    (hc : ∀ y, Continuous fun g => ρ g y)
    (V : Submodule ℝ E) [FiniteDimensional ℝ V]
    (hinv : ∀ g, ∀ y ∈ V, ρ g y ∈ V) (x : G) (y : E) (hy : y ∈ V) (hm : ρ x y ≠ y) :
    ∃ p : Representation G, p.map x ≠ 1 := by
  let σ : G →* (V →L[ℝ] V) :=
    { toFun := fun g => (ρ g).restrict (hinv g)
      map_one' := by
        apply ContinuousLinearMap.ext
        intro z
        apply Subtype.ext
        change ρ 1 z.val = z.val
        rw [map_one, one_apply_eq_self]
      map_mul' := by
        intro g h
        apply ContinuousLinearMap.ext
        intro z
        apply Subtype.ext
        change ρ (g * h) z.val = ρ g (ρ h z.val)
        rw [map_mul, mul_apply_eq_comp] }
  have hcont : Continuous σ := continuous_clm_apply.mpr fun z =>
    (hc z.val).subtype_mk (fun g => hinv g z.val z.property)
  have hnorm (g : G) : ‖σ g‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    rw [one_mul]
    exact (hiso g z.val).le
  refine ⟨{ E := V →L[ℝ] V, map := σ, cont := hcont, norm_le := hnorm }, ?_⟩
  intro h
  change σ x = 1 at h
  apply hm
  exact congrArg (fun T : V →L[ℝ] V => (T ⟨y, hy⟩).val) h

/-- Spectral separation for a compact symmetric operator commuting with the action. -/
theorem spectral (G : MG) [CompactSpace G] {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (ρ : G →* (E →L[ℝ] E))
    (hiso : ∀ g y, ‖ρ g y‖ = ‖y‖) (hc : ∀ y, Continuous fun g => ρ g y)
    (x : G) (v : E) (hv : ρ x v ≠ v) (T : E →L[ℝ] E) (ht : IsCompactOperator T)
    (hs : T.IsSymmetric) (hcomm : ∀ g y, T (ρ g y) = ρ g (T y))
    (hker : ∀ y, T y = 0 → inner ℝ v y = 0) :
    ∃ p : Representation G, p.map x ≠ 1 := by
  have hinner := (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℝ) (ρ x)).mp (hiso x)
  have hm : ∃ μ : ℝ, μ ≠ 0 ∧ ∃ y ∈ eigenspace T.toLinearMap μ, ρ x y ≠ y := by
    by_contra! hfix
    have horth : ρ x v - v ∈ (⨆ μ, eigenspace T.toLinearMap μ)ᗮ := by
      rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
      intro μ
      apply (Submodule.mem_orthogonal' _ _).mpr
      intro y hy
      rw [inner_sub_left, sub_eq_zero]
      by_cases hμ : μ = 0
      · rw [hμ, eigenspace_zero, LinearMap.mem_ker] at hy
        have hzero : T (ρ x⁻¹ y) = 0 := by
          rw [hcomm, show T y = 0 from hy, map_zero]
        have he := hinner v (ρ x⁻¹ y)
        rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one,
          one_apply_eq_self, hker _ hzero] at he
        exact he.trans (hker y hy).symm
      · have he := hinner v y
        rw [hfix μ hμ y hy] at he
        exact he
    rw [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot ht hs,
      Submodule.mem_bot, sub_eq_zero] at horth
    exact hv horth
  obtain ⟨μ, hμ, y, hy, hmove⟩ := hm
  have : FiniteDimensional ℝ (eigenspace T.toLinearMap μ) :=
    ContinuousLinearMap.finite_dimensional_eigenspace ht μ hμ
  refine separates_on_subspace G ρ hiso hc (eigenspace T.toLinearMap μ) ?_ x y hy hmove
  intro g z hz
  rw [mem_eigenspace_iff] at hz ⊢
  change T (ρ g z) = μ • ρ g z
  rw [hcomm, show T z = μ • z from hz, map_smul]

end IU17101
