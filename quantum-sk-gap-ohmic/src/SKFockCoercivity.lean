module

public import SKFockCoupling

@[expose] public section

namespace SKFock

open scoped BigOperators ENNReal

variable {L : Type*} [Fintype L] [DecidableEq L]

theorem bath_form_exact (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (u : bathDomain Ω) :
    inner ℝ (u : Fock L) (bathAction Ω u) = ∑ j, Ω j * ‖destroyOn Ω hΩ j u‖^2 := by
  rw [lp.inner_eq_tsum]
  have hterm (j : L) : Summable (fun q => (q.2 j : ℝ) * (u.1 q)^2) :=
    (bathDomain_to_modeDomain Ω hΩ j u).of_nonneg_of_le (fun _ => by positivity)
      (fun _ => mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  calc
    _ = ∑' q, ∑ j, Ω j * ((q.2 j : ℝ) * (u.1 q)^2) := by
      apply tsum_congr
      intro q
      change inner ℝ (u.1 q) (energy Ω q * u.1 q) = _
      rw [Real.inner_apply, energy]
      simp_rw [← mul_assoc]
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ j, ∑' q, Ω j * ((q.2 j : ℝ) * (u.1 q)^2) :=
      Summable.tsum_finsetSum fun j _ => (hterm j).mul_left _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [tsum_mul_left]
      exact congrArg (fun t => Ω j * t)
        (annihilator_norm_sq j u.1 (bathDomain_to_modeDomain Ω hΩ j u)).symm

omit [Fintype L] [DecidableEq L] in
theorem spinZ_symmetric (u v : Fock L) : inner ℝ (spinZ u) v = inner ℝ u (spinZ v) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro q
  simp only [spinZ_at, Real.inner_apply]
  ring

omit [Fintype L] [DecidableEq L] in
theorem spinZ_norm_le (u : Fock L) : ‖spinZ u‖ ≤ ‖u‖ := by
  change ‖diagonalVector spinSign 1 (fun q => (spinSign_abs q).le) u‖ ≤ ‖u‖
  exact (one_mul ‖u‖) ▸ diagonalVector_norm_le spinSign 1 zero_le_one _ u

theorem spinZ_coordinate_form (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (j : L) (u : bathDomain Ω) :
    inner ℝ (u : Fock L) (spinZ (createOn Ω hΩ j u + destroyOn Ω hΩ j u)) =
      2 * inner ℝ (spinZ (u : Fock L)) (destroyOn Ω hΩ j u) := by
  rw [map_add, inner_add_right]
  have h := spinZ_created_destroyed_adjoint Ω hΩ j u u
  rw [real_inner_comm] at h
  have hh : inner ℝ (u : Fock L) (spinZ (createOn Ω hΩ j u)) =
      inner ℝ (u : Fock L) (spinZ (destroyOn Ω hΩ j u)) :=
    (real_inner_comm _ _).trans (spinZ_created_destroyed_adjoint Ω hΩ j u u)
  rw [hh, ← spinZ_symmetric, two_mul]

omit [Fintype L] [DecidableEq L] in
theorem weighted_young_energy {Ω A U V : ℝ} (hΩ : 0 < Ω) :
    2 * A * U * V ≤ Ω / 2 * V^2 + (2 * A^2 / Ω) * U^2 := by
  apply (mul_le_mul_iff_of_pos_left (show 0 < 2 * Ω by positivity)).mp
  rw [show 2 * Ω * (Ω / 2 * V^2 + 2 * A^2 / Ω * U^2) =
    Ω^2 * V^2 + 4 * A^2 * U^2 by field_simp; ring]
  nlinarith [sq_nonneg (Ω * V - 2 * A * U)]

/-- Exact form coercivity, uniform over the original domain, prior to any Mehler identification. -/
theorem original_coercive (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (Γ : ℝ) (g : L → ℝ)
    (u : bathDomain Ω) :
    (1/2 : ℝ) * inner ℝ (u : Fock L) (bathAction Ω u) -
      (|Γ| + ∑ j, 2 * (g j)^2 / Ω j) * ‖(u : Fock L)‖^2 ≤
      inner ℝ (u : Fock L) (coupled Ω hΩ Γ g u) := by
  let x : Fock L := u
  have hgam : -(|Γ| * ‖x‖^2) ≤ (-Γ) * inner ℝ x (spinXLinear x) := by
    have h := abs_real_inner_le_norm x (spinXLinear x)
    rw [show ‖spinXLinear x‖ = ‖x‖ from spinFlipVector_norm _, ← pow_two] at h
    have h' : |(-Γ) * inner ℝ x (spinXLinear x)| ≤ |Γ| * ‖x‖^2 := by
      rw [abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
    exact (neg_le_neg h').trans (neg_abs_le _)
  have hj (j : L) : -(Ω j / 2 * ‖destroyOn Ω hΩ j u‖^2) -
      (2 * (g j)^2 / Ω j) * ‖x‖^2 ≤
      g j * inner ℝ x (spinZ (createOn Ω hΩ j u + destroyOn Ω hΩ j u)) := by
    change _ ≤ g j * inner ℝ (u : Fock L) _
    rw [spinZ_coordinate_form]
    have hs : |inner ℝ (spinZ x) (destroyOn Ω hΩ j u)| ≤
        ‖x‖ * ‖destroyOn Ω hΩ j u‖ :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (spinZ_norm_le _) (norm_nonneg _))
    have hy := weighted_young_energy (A := |g j|) (U := ‖x‖)
      (V := ‖destroyOn Ω hΩ j u‖) (hΩ j)
    rw [sq_abs] at hy
    have hu : |g j * (2 * inner ℝ (spinZ x) (destroyOn Ω hΩ j u))| ≤
        Ω j / 2 * ‖destroyOn Ω hΩ j u‖^2 + (2 * (g j)^2 / Ω j) * ‖x‖^2 := by
      rw [abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
      exact (show |g j| * (2 * |inner ℝ (spinZ x) (destroyOn Ω hΩ j u)|) ≤
        2 * |g j| * ‖x‖ * ‖destroyOn Ω hΩ j u‖ by
          nlinarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * |g j| by positivity)]).trans hy
    have hl : -(Ω j / 2 * ‖destroyOn Ω hΩ j u‖^2) -
        (2 * (g j)^2 / Ω j) * ‖x‖^2 =
        -(Ω j / 2 * ‖destroyOn Ω hΩ j u‖^2 + (2 * (g j)^2 / Ω j) * ‖x‖^2) := by ring
    rw [hl]
    exact (neg_le_neg hu).trans (neg_abs_le _)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ => hj j
  simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib] at hsum
  rw [← Finset.sum_mul] at hsum
  have hhalf : (∑ j, Ω j / 2 * ‖destroyOn Ω hΩ j u‖^2) =
      (1/2 : ℝ) * (∑ j, Ω j * ‖destroyOn Ω hΩ j u‖^2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hhalf] at hsum
  rw [bath_form_exact Ω hΩ u]
  change (1/2 : ℝ) * _ - _ ≤ inner ℝ (u : Fock L) (bathAction Ω u + perturbation Ω hΩ Γ g u)
  simp only [perturbation, inner_add_right, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.sum_apply, ContinuousLinearMap.coe_coe,
    inner_smul_right, inner_sum]
  rw [bath_form_exact Ω hΩ u]
  nlinarith [hgam, hsum]

end SKFock

#print axioms SKFock.bath_form_exact
#print axioms SKFock.original_coercive
