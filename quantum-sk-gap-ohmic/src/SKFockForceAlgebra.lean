module

public import SKFockModeAlgebra

@[expose] public section

namespace SKFock

open scoped BigOperators ENNReal

variable {L : Type*} [Fintype L] [DecidableEq L]

noncomputable def rawHamiltonian (Ω : L → ℝ) (Γ : ℝ) (g : L → ℝ) : RawOp L :=
  rawDiag (energy Ω) + (-Γ) • rawX + ∑ k, g k • (rawZ * rawSum k)

noncomputable def rawPosition (Ω : L → ℝ) (j : L) : RawOp L :=
  (Real.sqrt (2 * Ω j))⁻¹ • rawSum j

theorem rawHamiltonian_exact (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (Γ : ℝ)
    (g : L → ℝ) (u : bathDomain Ω) (q : Index L) :
    rawHamiltonian Ω Γ g u.1 q = coupled Ω hΩ Γ g u q := by
  simp only [rawHamiltonian, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
  change energy Ω q * u.1 q + (-Γ) * u.1 (flipEquiv q) +
    ∑ l, g l * (spinSign q * rawSum l u.1 q) =
      energy Ω q * u.1 q + perturbation Ω hΩ Γ g u q
  rw [perturbation_at]
  simp only [rawSum, LinearMap.add_apply, Pi.add_apply, rawRaise_at, rawLower_at]
  ring

omit [Fintype L] in
theorem x_bracket (j : L) :
    bracket rawX (rawSum j) = 0 ∧ bracket rawX (rawDifference j) = 0 := by
  have h₁ : rawX * rawLower j = rawLower j * rawX := rawX_comm_coord j _ _
  have h₂ : rawX * rawRaise j = rawRaise j * rawX := rawX_comm_coord j _ _
  constructor <;> simp only [bracket, rawSum, rawDifference, mul_add, add_mul, mul_sub, sub_mul,
    h₁, h₂, sub_self]

omit [Fintype L] in
theorem z_bracket (j : L) :
    bracket rawZ (rawSum j) = 0 ∧ bracket rawZ (rawDifference j) = 0 := by
  have h₁ : rawZ * rawLower j = rawLower j * rawZ := rawZ_comm_coord j _ _
  have h₂ : rawZ * rawRaise j = rawRaise j * rawZ := rawZ_comm_coord j _ _
  constructor <;> simp only [bracket, rawSum, rawDifference, mul_add, add_mul, mul_sub, sub_mul,
    h₁, h₂, sub_self]

theorem interaction_bracket_sum (g : L → ℝ) (j : L) :
    bracket (∑ k, g k • (rawZ * rawSum k)) (rawSum j) = 0 := by
  change bracketLeft (rawSum j) _ = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro k _
  change bracket (g k • (rawZ * rawSum k)) (rawSum j) = 0
  rw [bracket_smul_left, bracket_mul_left, (z_bracket j).1, zero_mul, add_zero]
  by_cases h : k = j
  · subst k
    simp [bracket]
  · rw [(bracket_sum_other k j h).1, mul_zero, smul_zero]

theorem interaction_bracket_difference (g : L → ℝ) (j : L) :
    bracket (∑ k, g k • (rawZ * rawSum k)) (rawDifference j) = (2 * g j) • rawZ := by
  change bracketLeft (rawDifference j) _ = _
  rw [map_sum, Finset.sum_eq_single j]
  · change bracket (g j • (rawZ * rawSum j)) (rawDifference j) = _
    rw [bracket_smul_left, bracket_mul_left, (z_bracket j).2, zero_mul, add_zero,
      bracket_sum_difference_same, mul_smul_comm, mul_one, smul_smul, mul_comm]
  · intro k _ h
    change bracket (g k • (rawZ * rawSum k)) (rawDifference j) = 0
    rw [bracket_smul_left, bracket_mul_left, (z_bracket j).2, (bracket_sum_other k j h).2,
      zero_mul, mul_zero, add_zero, smul_zero]
  · simp

theorem rawH_bracket_sum (Ω : L → ℝ) (Γ : ℝ) (g : L → ℝ) (j : L) :
    bracket (rawHamiltonian Ω Γ g) (rawSum j) = Ω j • rawDifference j := by
  rw [rawHamiltonian, bracket_add_left, bracket_add_left, bracket_smul_left, (x_bracket j).1,
    interaction_bracket_sum, smul_zero, add_zero, add_zero, rawSum, bracket_add_right,
    bath_bracket_rawRaise, bath_bracket_rawLower, rawDifference, smul_sub]
  rw [sub_eq_add_neg]
  exact congrArg (fun v => Ω j • rawRaise j + v) (neg_smul (Ω j) (rawLower j))

theorem rawH_bracket_difference (Ω : L → ℝ) (Γ : ℝ) (g : L → ℝ) (j : L) :
    bracket (rawHamiltonian Ω Γ g) (rawDifference j) = Ω j • rawSum j + (2 * g j) • rawZ := by
  rw [rawHamiltonian, bracket_add_left, bracket_add_left, bracket_smul_left, (x_bracket j).2,
    interaction_bracket_difference, smul_zero, add_zero, rawDifference, bracket_sub_right,
    bath_bracket_rawRaise, bath_bracket_rawLower, rawSum, smul_add]
  have hn : (-Ω j) • rawLower j = -(Ω j • rawLower j) := neg_smul (Ω j) (rawLower j)
  rw [hn, sub_neg_eq_add]

theorem rawH_bracket_position (Ω : L → ℝ) (Γ : ℝ) (g : L → ℝ) (j : L) :
    bracket (rawHamiltonian Ω Γ g) (rawPosition Ω j) =
      ((Real.sqrt (2 * Ω j))⁻¹ * Ω j) • rawDifference j := by
  rw [rawPosition, bracket_smul_right, rawH_bracket_sum, smul_smul]

/-- Exact unit-mass operator equation [H,[H,Q_j]]=Ω_j² Q_j−c_j Z,
where c_j=−sqrt(2Ω_j) g_j. -/
theorem raw_force_equation (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (Γ : ℝ) (g : L → ℝ) (j : L) :
    bracket (rawHamiltonian Ω Γ g) (bracket (rawHamiltonian Ω Γ g) (rawPosition Ω j)) =
      (Ω j)^2 • rawPosition Ω j + (Real.sqrt (2 * Ω j) * g j) • rawZ := by
  rw [rawH_bracket_position, bracket_smul_right, rawH_bracket_difference, smul_add,
    smul_smul, smul_smul, rawPosition, smul_smul]
  have hpos : 0 < Real.sqrt (2 * Ω j) := Real.sqrt_pos.2 (mul_pos (by norm_num) (hΩ j))
  have hsq : (Real.sqrt (2 * Ω j))^2 = 2 * Ω j := Real.sq_sqrt (mul_nonneg (by norm_num) (hΩ j).le)
  have ha : (Real.sqrt (2 * Ω j))⁻¹ * Ω j * Ω j =
    (Ω j)^2 * (Real.sqrt (2 * Ω j))⁻¹ := by ring
  have hb : (Real.sqrt (2 * Ω j))⁻¹ * Ω j * (2 * g j) = Real.sqrt (2 * Ω j) * g j := by
    let a := Real.sqrt (2 * Ω j)
    change a⁻¹ * Ω j * (2 * g j) = a * g j
    have hn : a ≠ 0 := hpos.ne'
    apply (mul_left_cancel₀ hn : a * _ = a * _ → _)
    calc
      _ = 2 * Ω j * g j := by field_simp
      _ = a^2 * g j := congrArg (fun w => w * g j) hsq.symm
      _ = _ := by ring
  rw [ha, hb]

theorem raw_force_double_bracket_Z (Ω : L → ℝ) (Γ : ℝ) (g : L → ℝ) (j : L) :
    bracket rawZ (bracket (rawHamiltonian Ω Γ g) (rawPosition Ω j)) = 0 := by
  rw [rawH_bracket_position, bracket_smul_right, (z_bracket j).2, smul_zero]

theorem raw_force_double_bracket_Q (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (Γ : ℝ) (g : L → ℝ)
    (k j : L) : bracket (rawPosition Ω k) (bracket (rawHamiltonian Ω Γ g) (rawPosition Ω j)) =
      if k = j then 1 else 0 := by
  rw [rawH_bracket_position, rawPosition, bracket_smul_left, bracket_smul_right, smul_smul]
  by_cases h : k = j
  · subst k
    rw [if_pos rfl, bracket_sum_difference_same, smul_smul]
    have hpos : 0 < Real.sqrt (2 * Ω j) := Real.sqrt_pos.2 (mul_pos (by norm_num) (hΩ j))
    have hsq : (Real.sqrt (2 * Ω j))^2 = 2 * Ω j := Real.sq_sqrt (mul_nonneg (by norm_num) (hΩ j).le)
    have he : (Real.sqrt (2 * Ω j))⁻¹ * ((Real.sqrt (2 * Ω j))⁻¹ * Ω j) * 2 = 1 := by
      rw [show (Real.sqrt (2 * Ω j))⁻¹ * ((Real.sqrt (2 * Ω j))⁻¹ * Ω j) * 2 =
        ((Real.sqrt (2 * Ω j))^2)⁻¹ * (2 * Ω j) by simp [← inv_pow]; ring]
      rw [hsq, inv_mul_cancel₀ (mul_ne_zero (by norm_num) (hΩ j).ne')]
    rw [he, one_smul]
  · rw [if_neg h, (bracket_sum_other k j h).2, smul_zero]

end SKFock

#print axioms SKFock.rawHamiltonian_exact
#print axioms SKFock.raw_force_equation
#print axioms SKFock.raw_force_double_bracket_Z
#print axioms SKFock.raw_force_double_bracket_Q
