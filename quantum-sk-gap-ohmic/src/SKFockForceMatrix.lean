module

public import SKFockForceAlgebra
public import SKFockMoments

@[expose] public section

namespace SKFock

open scoped BigOperators ENNReal

variable {L : Type*} [Fintype L] [DecidableEq L]

omit [DecidableEq L] in
noncomputable def powerTwoVector (f : Raw L) (hf : PowerDomain 2 f) : Fock L :=
  ⟨f, (square_summable_iff f).mp
    (by simpa only [PowerDomain, pow_zero, one_mul] using powerDomain_mono (by decide : 0 ≤ 2) hf)⟩

omit [DecidableEq L] in
theorem powerTwoVector_mem_bathDomain (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (f : Raw L)
    (hf : PowerDomain 2 f) : powerTwoVector f hf ∈ bathDomain Ω := by
  obtain ⟨M, hM⟩ := Finite.exists_le Ω
  let R := max M 0
  have hR : 0 ≤ R := le_max_right _ _
  change Memℓp (fun q => energy Ω q * f q) 2
  apply (square_summable_iff _).mp
  apply (hf.mul_left (R^2)).of_nonneg_of_le (fun _ => sq_nonneg _)
  intro q
  have hn := number_nonneg q
  have h : energy Ω q ≤ R * (number q + 1) := by
    have h' := energy_le_number_mul Ω R (fun j => (hM j).trans (le_max_left _ _)) q
    linarith
  have hh := (sq_le_sq₀ (energy_nonneg Ω (fun j => (hΩ j).le) q) (by positivity)).2 h
  simp only [mul_pow] at hh ⊢
  nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg (f q))]

omit [DecidableEq L] in
noncomputable def powerTwoInDomain (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j)
    (f : Raw L) (hf : PowerDomain 2 f) : bathDomain Ω :=
  ⟨powerTwoVector f hf, powerTwoVector_mem_bathDomain Ω hΩ f hf⟩

theorem rawPosition_exact (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (j : L) (u : bathDomain Ω)
    (q : Index L) : rawPosition Ω j u.1 q = physicalQ Ω hΩ j u q := by
  simp only [rawPosition, physicalQ, rawSum, LinearMap.smul_apply, LinearMap.add_apply,
    Pi.smul_apply, Pi.add_apply, rawRaise_at, rawLower_at, smul_eq_mul]
  rfl

theorem rawPosition_power (Ω : L → ℝ) (j : L) {u : Raw L} {k : ℕ}
    (hu : PowerDomain (k+1) u) : PowerDomain k (rawPosition Ω j u) := by
  have h := powerDomain_smul (powerDomain_add (powerDomain_raise j hu) (powerDomain_lower j hu))
    (Real.sqrt (2 * Ω j))⁻¹
  simp only [rawPosition, rawSum, LinearMap.smul_apply, LinearMap.add_apply]
  convert h using 1
  funext q
  change (Real.sqrt (2 * Ω j))⁻¹ * ((rawRaise j) u q + (rawLower j) u q) = _
  rw [rawRaise_at, rawLower_at]

theorem rawVelocity_power (Ω : L → ℝ) (Γ : ℝ) (g : L → ℝ) (j : L) {u : Raw L} {k : ℕ}
    (hu : PowerDomain (k+1) u) :
    PowerDomain k (bracket (rawHamiltonian Ω Γ g) (rawPosition Ω j) u) := by
  rw [rawH_bracket_position]
  have h := powerDomain_smul (powerDomain_add (powerDomain_raise j hu)
    (powerDomain_smul (powerDomain_lower j hu) (-1))) ((Real.sqrt (2 * Ω j))⁻¹ * Ω j)
  simp only [rawDifference, LinearMap.smul_apply, LinearMap.sub_apply]
  convert h using 1
  funext q
  change ((Real.sqrt (2 * Ω j))⁻¹ * Ω j) * ((rawRaise j) u q - (rawLower j) u q) = _
  rw [rawRaise_at, rawLower_at]
  ring

theorem rawH_eigen (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (Γ : ℝ) (g : L → ℝ)
    (ell : ℝ) (u : bathDomain Ω) (hu : coupled Ω hΩ Γ g u = ell • u.1) :
    rawHamiltonian Ω Γ g u.1 = ell • (u.1 : Raw L) := by
  funext q
  rw [rawHamiltonian_exact Ω hΩ Γ g u q, hu]
  rfl

theorem comm_against_eigen (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (Γ : ℝ) (g : L → ℝ)
    (ell : ℝ) (u w : bathDomain Ω) (hu : coupled Ω hΩ Γ g u = ell • u.1)
    (B : RawOp L) (hB : B u.1 = (w.1 : Raw L)) :
    bracket (rawHamiltonian Ω Γ g) B u.1 =
      ((coupled Ω hΩ Γ g w - ell • w.1 : Fock L) : Raw L) := by
  change rawHamiltonian Ω Γ g (B u.1) - B (rawHamiltonian Ω Γ g u.1) = _
  rw [hB, rawH_eigen Ω hΩ Γ g ell u hu, map_smul, hB]
  funext q
  change rawHamiltonian Ω Γ g w.1 q - (ell * w.1 q) =
    coupled Ω hΩ Γ g w q - (ell * w.1 q)
  rw [rawHamiltonian_exact Ω hΩ]

theorem inner_comm_shift (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (Γ : ℝ) (g : L → ℝ)
    (ell e : ℝ) (w v : bathDomain Ω) (hv : coupled Ω hΩ Γ g v = e • v.1) :
    inner ℝ (coupled Ω hΩ Γ g w - ell • w.1) (v : Fock L) =
      (e-ell) * inner ℝ (w : Fock L) (v : Fock L) := by
  have hh := coupled_symmetric Ω hΩ Γ g w v
  rw [hv, inner_smul_right] at hh
  rw [inner_sub_left, hh, inner_smul_left, RCLike.conj_to_real]
  ring

/-- Exact original matrix equation (Ω_j²−(E_v−E_u)²)Q_uv =
c_j·Z_uv, c_j=−sqrt(2Ω_j)g_j, with actual domain justification. -/
theorem actual_force_matrix_eom (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (Γ : ℝ) (g : L → ℝ)
    (ell e : ℝ) (u v : bathDomain Ω) (hu : coupled Ω hΩ Γ g u = ell • u.1)
    (hv : coupled Ω hΩ Γ g v = e • v.1) (j : L) :
    ((Ω j)^2 - (e-ell)^2) * inner ℝ (physicalQ Ω hΩ j u) (v : Fock L) =
      (-Real.sqrt (2 * Ω j) * g j) * inner ℝ (spinZ (u : Fock L)) (v : Fock L) := by
  let H := rawHamiltonian Ω Γ g
  let Q := rawPosition Ω j
  let C := bracket H Q
  have hp := original_eigenvector_all_half_powers Ω hΩ Γ g ell u hu 3
  let q := powerTwoInDomain Ω hΩ (Q u.1) (rawPosition_power Ω j hp)
  let p := powerTwoInDomain Ω hΩ (C u.1) (rawVelocity_power Ω Γ g j hp)
  have hq : q.1 = physicalQ Ω hΩ j u :=
    lp.ext (funext (rawPosition_exact Ω hΩ j u))
  have hpEq : p.1 = coupled Ω hΩ Γ g q - ell • q.1 :=
    lp.ext (comm_against_eigen Ω hΩ Γ g ell u q hu Q rfl)
  have hppEq : coupled Ω hΩ Γ g p - ell • p.1 =
      (Ω j)^2 • q.1 + (Real.sqrt (2 * Ω j) * g j) • spinZ (u : Fock L) := by
    apply lp.ext
    rw [← comm_against_eigen Ω hΩ Γ g ell u p hu C rfl]
    change bracket (rawHamiltonian Ω Γ g) (bracket (rawHamiltonian Ω Γ g) (rawPosition Ω j))
      u.1 = _
    rw [raw_force_equation Ω hΩ]
    rfl
  have h₁ := inner_comm_shift Ω hΩ Γ g ell e q v hv
  rw [← hpEq] at h₁
  have h₂ := inner_comm_shift Ω hΩ Γ g ell e p v hv
  rw [hppEq, inner_add_left, inner_smul_left, inner_smul_left,
    RCLike.conj_to_real, RCLike.conj_to_real, h₁, hq] at h₂
  nlinarith [h₂]

end SKFock

#print axioms SKFock.powerTwoVector_mem_bathDomain
#print axioms SKFock.actual_force_matrix_eom
