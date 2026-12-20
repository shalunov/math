module

public import SKFockThermal

@[expose] public section

namespace SKFock

open scoped BigOperators ENNReal

variable {L : Type*} [Fintype L] [DecidableEq L]

noncomputable def physicalQ (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (j : L) :
    bathDomain Ω →ₗ[ℝ] Fock L :=
  (Real.sqrt (2 * Ω j))⁻¹ • (createOn Ω hΩ j + destroyOn Ω hΩ j)

theorem physicalQ_symmetric (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (j : L)
    (u v : bathDomain Ω) :
    inner ℝ (physicalQ Ω hΩ j u) (v : Fock L) =
      inner ℝ (u : Fock L) (physicalQ Ω hΩ j v) := by
  simp only [physicalQ, LinearMap.smul_apply, LinearMap.add_apply, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, inner_add_left, inner_add_right]
  have h := creator_annihilator_adjoint_identity j u.1 v.1
    (bathDomain_to_modeDomain Ω hΩ j u) (bathDomain_to_modeDomain Ω hΩ j v)
  have hv := creator_annihilator_adjoint_identity j v.1 u.1
    (bathDomain_to_modeDomain Ω hΩ j v) (bathDomain_to_modeDomain Ω hΩ j u)
  congr 1
  change inner ℝ (creator j u.1 (bathDomain_to_modeDomain Ω hΩ j u)) v.1 +
    inner ℝ (annihilator j u.1 (bathDomain_to_modeDomain Ω hΩ j u)) v.1 =
    inner ℝ u.1 (creator j v.1 (bathDomain_to_modeDomain Ω hΩ j v)) +
    inner ℝ u.1 (annihilator j v.1 (bathDomain_to_modeDomain Ω hΩ j v))
  rw [h]
  have hh : inner ℝ (annihilator j u.1 (bathDomain_to_modeDomain Ω hΩ j u)) v.1 =
      inner ℝ u.1 (creator j v.1 (bathDomain_to_modeDomain Ω hΩ j v)) :=
    (real_inner_comm _ _).trans (hv.symm.trans (real_inner_comm _ _))
  rw [hh, add_comm]

theorem norm_create_eq_destroy (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (j : L) (u : bathDomain Ω) :
    ‖createOn Ω hΩ j u‖^2 = ‖destroyOn Ω hΩ j u‖^2 + ‖u.1‖^2 := by
  let h := bathDomain_to_modeDomain Ω hΩ j u
  change ‖creator j u.1 h‖^2 = ‖annihilator j u.1 h‖^2 + ‖u.1‖^2
  rw [creator_norm_sq, annihilator_norm_sq, norm_sq_occupation]
  have hn : Summable (fun q => (q.2 j : ℝ) * (u.1 q)^2) :=
    h.of_nonneg_of_le (fun _ => by positivity)
      (fun _ => mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  rw [← hn.tsum_add (square_summable u.1)]
  exact tsum_congr fun q => by ring

theorem destroy_bound_on_normalized_eigenvector (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (Γ : ℝ)
    (g : L → ℝ) (ell : ℝ) (u : bathDomain Ω) (hn : ‖u.1‖ = 1)
    (he : coupled Ω hΩ Γ g u = ell • u.1) (j : L) :
    ‖destroyOn Ω hΩ j u‖^2 ≤ (2/Ω j) * (ell + (|Γ| + ∑ k, 2 * (g k)^2 / Ω k)) := by
  have hh := original_coercive Ω hΩ Γ g u
  rw [he, inner_smul_right, real_inner_self_eq_norm_sq, bath_form_exact Ω hΩ u,
    show ‖(u : Fock L)‖ = 1 from hn, one_pow, mul_one, mul_one] at hh
  have hs : Ω j * ‖destroyOn Ω hΩ j u‖^2 ≤ ∑ k, Ω k * ‖destroyOn Ω hΩ k u‖^2 :=
    Finset.single_le_sum (f := fun k => Ω k * ‖destroyOn Ω hΩ k u‖^2)
      (fun k _ => mul_nonneg (hΩ k).le (sq_nonneg _)) (Finset.mem_univ j)
  apply (mul_le_mul_iff_of_pos_left (hΩ j)).mp
  rw [show Ω j * (2 / Ω j * (ell + (|Γ| + ∑ k, 2 * (g k)^2 / Ω k))) =
    2 * (ell + (|Γ| + ∑ k, 2 * (g k)^2 / Ω k)) by field_simp [(hΩ j).ne']]
  linarith

theorem normalized_eigenvalue_shift_nonneg (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j)
    (Γ : ℝ) (g : L → ℝ) (ell : ℝ) (u : bathDomain Ω) (hn : ‖u.1‖ = 1)
    (he : coupled Ω hΩ Γ g u = ell • u.1) :
    0 ≤ ell + (|Γ| + ∑ j, 2 * (g j)^2 / Ω j) := by
  have hh := original_coercive Ω hΩ Γ g u
  rw [he, inner_smul_right, real_inner_self_eq_norm_sq, bath_form_exact Ω hΩ u,
    show ‖(u : Fock L)‖ = 1 from hn, one_pow, mul_one, mul_one] at hh
  have hs : 0 ≤ ∑ j, Ω j * ‖destroyOn Ω hΩ j u‖^2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hΩ j).le (sq_nonneg _)
  linarith

theorem physicalQ_norm_on_normalized_eigenvector (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (Γ : ℝ)
    (g : L → ℝ) (ell : ℝ) (u : bathDomain Ω) (hn : ‖u.1‖ = 1)
    (he : coupled Ω hΩ Γ g u = ell • u.1) (j : L) :
    ‖physicalQ Ω hΩ j u‖^2 ≤ ((Real.sqrt (2*Ω j))⁻¹)^2 *
      (4 * ((2/Ω j) * (ell + (|Γ| + ∑ k, 2 * (g k)^2 / Ω k))) + 2) := by
  simp only [physicalQ, LinearMap.smul_apply, LinearMap.add_apply, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have h := norm_add_le (createOn Ω hΩ j u) (destroyOn Ω hΩ j u)
  have h₁ := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ ‖createOn Ω hΩ j u‖ +
    ‖destroyOn Ω hΩ j u‖)).2 h
  have h₂ := norm_create_eq_destroy Ω hΩ j u
  rw [hn, one_pow] at h₂
  have h₃ := destroy_bound_on_normalized_eigenvector Ω hΩ Γ g ell u hn he j
  nlinarith [sq_nonneg (‖createOn Ω hΩ j u‖ - ‖destroyOn Ω hΩ j u‖)]

omit [Fintype L] [DecidableEq L] in
theorem thermal_linear_weight_bound (β c ell : ℝ) (hβ : 0 < β) :
    Real.exp (-β * ell) * (ell + c) ≤
      (2/β) * Real.exp (β * c / 2) * Real.exp (-(β/2) * ell) := by
  have h := Real.add_one_le_exp ((β/2)*(ell+c))
  have h' : ell+c ≤ (2/β) * Real.exp ((β/2)*(ell+c)) := by
    have ht : 0 < β/2 := by positivity
    rw [show (2 : ℝ)/β = 1/(β/2) by ring, one_div_mul_eq_div, le_div_iff₀ ht]
    linarith
  calc
    _ ≤ Real.exp (-β * ell) * ((2/β) * Real.exp ((β/2)*(ell+c))) :=
      mul_le_mul_of_nonneg_left h' (Real.exp_nonneg _)
    _ = _ := by
      rw [mul_left_comm, ← Real.exp_add, mul_assoc (2/β), ← Real.exp_add]
      congr 2
      ring

theorem original_thermal_position_moment {I : Type*} (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j)
    (Γ : ℝ) (g : L → ℝ) (b : HilbertBasis I ℝ (Fock L)) (ell : I → ℝ)
    (u : I → bathDomain Ω) (hu : ∀ i, (u i : Fock L) = b i)
    (he : ∀ i, coupled Ω hΩ Γ g (u i) = ell i • b i) (β : ℝ) (hβ : 0 < β) (j : L) :
    Summable (fun i => Real.exp (-β * ell i) * ‖physicalQ Ω hΩ j (u i)‖^2) := by
  let c := |Γ| + ∑ k, 2 * (g k)^2 / Ω k
  have h₀ (i : I) : ‖(u i : Fock L)‖ = 1 := (congrArg norm (hu i)).trans (b.orthonormal.1 i)
  have hE (i : I) : coupled Ω hΩ Γ g (u i) = ell i • (u i : Fock L) := (hu i).symm ▸ he i
  have hB : ∀ i, ∃ v : bathDomain Ω, (v : Fock L) = b i ∧ coupled Ω hΩ Γ g v = ell i • b i :=
    fun i => ⟨u i, hu i, he i⟩
  have hβ₀ := original_gibbs_summable Ω hΩ Γ g b ell hB β hβ
  have hβ₁ := original_gibbs_summable Ω hΩ Γ g b ell hB (β/2) (by positivity)
  have hm : Summable (fun i => Real.exp (-β * ell i) * (ell i + c)) :=
    (hβ₁.mul_left ((2/β) * Real.exp (β * c / 2))).of_nonneg_of_le
      (fun i => mul_nonneg (Real.exp_nonneg _) (normalized_eigenvalue_shift_nonneg Ω hΩ Γ g
        (ell i) (u i) (h₀ i) (hE i))) (fun i => thermal_linear_weight_bound β c (ell i) hβ)
  let C := ((Real.sqrt (2 * Ω j))⁻¹)^2
  have hd : Summable (fun i => C *
      ((4 * (2 / Ω j)) * (Real.exp (-β * ell i) * (ell i+c)) + 2 * Real.exp (-β * ell i))) :=
    ((hm.mul_left (4 * (2/Ω j))).add (hβ₀.mul_left 2)).mul_left C
  apply hd.of_nonneg_of_le (fun _ => mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))
  intro i
  have h := physicalQ_norm_on_normalized_eigenvector Ω hΩ Γ g (ell i) (u i) (h₀ i) (hE i) j
  refine (mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)).trans_eq ?_
  change Real.exp (-β * ell i) * (C * (4 * ((2 / Ω j) * (ell i+c)) + 2)) = _
  ring

end SKFock

#print axioms SKFock.physicalQ_symmetric
#print axioms SKFock.physicalQ_norm_on_normalized_eigenvector
#print axioms SKFock.original_thermal_position_moment
