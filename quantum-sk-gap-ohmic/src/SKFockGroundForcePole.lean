module

public import SKFockThirdWardRows

@[expose] public section

namespace SKFock

open scoped InnerProductSpace BigOperators
variable {I L : Type*} [Fintype L] [DecidableEq L]

/-- Exact original finite-cutoff mixed Z-annihilator scalar. The ground
spectral denominator is Ω+ΔE, not Ω−ΔE or squared response frequency. -/
theorem original_ground_Z_lower_resolvent (Ω : L → ℝ) (hΩ : ∀ j,0<Ω j)
    (Γ : ℝ) (g : L → ℝ) (b : HilbertBasis I ℝ (Fock L)) (E : I → ℝ)
    (u : I → bathDomain Ω) (hu : ∀ i, (u i : Fock L)=b i)
    (he : ∀ i, coupled Ω hΩ Γ g (u i)=E i • b i) (i : I) (hm : ∀ j, E i≤E j) (l : L) :
    let z := spinZ (u i : Fock L)
    ⟪z,destroyOn Ω hΩ l (u i)⟫_ℝ =
      (-g l)*(∑' j, (⟪z,b j⟫_ℝ)^2/(Ω l+(E j-E i))) := by
  intro z
  let A := destroyOn Ω hΩ l (u i)
  have hC (j : I) : ⟪b j,A⟫_ℝ=(-g l)*⟪z,b j⟫_ℝ/(Ω l+(E j-E i)) := by
    apply (eq_div_iff (add_pos_of_pos_of_nonneg (hΩ l) (sub_nonneg.mpr (hm j))).ne').mpr
    rw [mul_comm,real_inner_comm A (b j)]
    exact original_ground_lower_row Ω hΩ Γ g b E u hu he i j l
  rw [← b.tsum_inner_mul_inner z A, ← tsum_mul_left]
  apply tsum_congr
  intro j
  rw [hC]
  ring

/-- The minus sign in the source third Ward identity is an exact positive
resolvent moment of the full ground transition row. No ring bond
correlation or Gaussian polynomial mark is used for this identity. -/
theorem original_ground_ZB_resolvent (Ω : L → ℝ) (hΩ : ∀ j,0<Ω j)
    (Γ : ℝ) (g : L → ℝ) (b : HilbertBasis I ℝ (Fock L)) (E : I → ℝ)
    (u : I → bathDomain Ω) (hu : ∀ i, (u i : Fock L)=b i)
    (he : ∀ i, coupled Ω hΩ Γ g (u i)=E i • b i) (i : I) (hm : ∀ j, E i≤E j) :
    let z := spinZ (u i : Fock L);
    -⟪z,wardBathField Ω hΩ g (u i)⟫_ℝ =
      ∑ l, 2*(g l)^2*(∑' j, (⟪z,b j⟫_ℝ)^2/(Ω l+(E j-E i))) := by
  intro z
  have hMode (l : L) : ⟪z,createOn Ω hΩ l (u i)+destroyOn Ω hΩ l (u i)⟫_ℝ =
      2*⟪z,destroyOn Ω hΩ l (u i)⟫_ℝ := by
    change ⟪spinZ (u i : Fock L),createOn Ω hΩ l (u i)+destroyOn Ω hΩ l (u i)⟫_ℝ = _
    rw [spinZ_symmetric (u i : Fock L) (createOn Ω hΩ l (u i)+destroyOn Ω hΩ l (u i))]
    exact spinZ_coordinate_form Ω hΩ l (u i)
  unfold wardBathField
  rw [inner_sum,← Finset.sum_neg_distrib]
  simp_rw [inner_smul_right,hMode]
  apply Finset.sum_congr rfl
  intro l _
  rw [original_ground_Z_lower_resolvent Ω hΩ Γ g b E u hu he i hm l]
  ring

end SKFock

#print axioms SKFock.original_ground_Z_lower_resolvent
#print axioms SKFock.original_ground_ZB_resolvent
