module

public import SKFockPower

@[expose] public section

namespace SKFock

open scoped BigOperators ENNReal

variable {L : Type*} [Fintype L] [DecidableEq L]

theorem perturbation_at (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (Γ : ℝ) (g : L → ℝ)
    (u : bathDomain Ω) (q : Index L) :
    perturbation Ω hΩ Γ g u q =
      (-Γ) * u.1 (flipEquiv q) +
        ∑ j, g j * (spinSign q * (raise j u.1 q + lower j u.1 q)) := by
  simp only [perturbation, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    Submodule.subtype_apply, LinearMap.sum_apply, ContinuousLinearMap.coe_coe]
  change (-Γ) * spinXLinear u.1 q +
    (lp.evalₗ (fun _ : Index L => ℝ) 2 (𝕜 := ℝ) q)
      (∑ j, g j • spinZ (createOn Ω hΩ j u + destroyOn Ω hΩ j u)) = _
  rw [map_sum]
  simp only [spinX_at]
  congr 1

theorem perturbation_powerDomain (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (Γ : ℝ) (g : L → ℝ)
    (u : bathDomain Ω) (k : ℕ) (hu : PowerDomain (k+1) u.1) :
    PowerDomain k (perturbation Ω hΩ Γ g u) := by
  have hX := powerDomain_smul (powerDomain_flip (powerDomain_mono (Nat.le_succ k) hu)) (-Γ)
  have hsum := powerDomain_sum (k := k) Finset.univ
    (fun j q => g j * (spinSign q * (raise j u.1 q + lower j u.1 q)))
    (fun j _ => powerDomain_smul
      (powerDomain_sign (powerDomain_add (powerDomain_raise j hu) (powerDomain_lower j hu))) (g j))
  have h := powerDomain_add hX hsum
  have he := funext (perturbation_at Ω hΩ Γ g u)
  exact he.symm ▸ h

omit [DecidableEq L] in
theorem exists_positive_frequency_lower (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j, δ ≤ Ω j := by
  classical
  let s : Finset ℝ := insert 1 (Finset.univ.image Ω)
  have hs : s.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨s.min' hs, ?_, fun j => Finset.min'_le _ _ (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem Ω (Finset.mem_univ j)))⟩
  have hmin := Finset.min'_mem s hs
  rcases Finset.mem_insert.mp hmin with h | h
  · rw [h]
    norm_num
  · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
    rw [← hj]
    exact hΩ j

omit [DecidableEq L] in
theorem powerDomain_two_of_bathDomain (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j)
    (u : bathDomain Ω) : PowerDomain 2 u.1 := by
  obtain ⟨δ, hδ, hmin⟩ := exists_positive_frequency_lower Ω hΩ
  apply powerDomain_from_energy (k := 0) Ω δ hδ hmin
  have hS := square_summable (bathPlus Ω δ u)
  simpa only [PowerDomain, pow_zero, one_mul, bathPlus_at] using hS

theorem original_eigenvector_all_half_powers (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (Γ : ℝ)
    (g : L → ℝ) (ell : ℝ) (u : bathDomain Ω) (he : coupled Ω hΩ Γ g u = ell • u.1) :
    ∀ k : ℕ, PowerDomain k u.1 := by
  obtain ⟨δ, hδ, hmin⟩ := exists_positive_frequency_lower Ω hΩ
  have h2 := powerDomain_two_of_bathDomain Ω hΩ u
  have huE (q : Index L) : (energy Ω q + δ) * u.1 q =
      (ell + δ) * u.1 q + (-1) * perturbation Ω hΩ Γ g u q := by
    have h := congrArg (fun v : Fock L => v q) he
    change energy Ω q * u.1 q + perturbation Ω hΩ Γ g u q = ell * u.1 q at h
    linarith
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hs : k ≤ 2
    · exact powerDomain_mono hs h2
    · let n := k - 2
      have hnk : n + 2 = k := by dsimp [n]; omega
      have hu₀ := ih n (show n < k by omega)
      have hu₁ := ih (n + 1) (show n + 1 < k by omega)
      rw [← hnk]
      apply powerDomain_from_energy Ω δ hδ hmin
      simp_rw [huE]
      exact powerDomain_add (powerDomain_smul hu₀ (ell + δ))
        (powerDomain_smul (perturbation_powerDomain Ω hΩ Γ g u n hu₁) (-1))

end SKFock

#print axioms SKFock.exists_positive_frequency_lower
#print axioms SKFock.perturbation_powerDomain
#print axioms SKFock.original_eigenvector_all_half_powers
