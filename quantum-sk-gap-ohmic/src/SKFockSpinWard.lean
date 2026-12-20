module

public import SKFockGroundRow

@[expose] public section

namespace SKFock

open scoped BigOperators

variable {L : Type*} [Fintype L] [DecidableEq L]

omit [Fintype L] [DecidableEq L] in
theorem spinSign_flip (q : Index L) : spinSign (flipEquiv q) = - spinSign q := by
  rcases q with ⟨b,n⟩
  cases b <;> norm_num [spinSign, flipEquiv]

omit [Fintype L] [DecidableEq L] in
theorem spinSign_sq (q : Index L) : (spinSign q)^2 = 1 := by
  rw [← sq_abs, spinSign_abs, one_pow]

omit [Fintype L] [DecidableEq L] in
theorem flip_z_inner_flip (v : Fock L) :
    inner ℝ (spinXLinear (spinZ v)) (spinZ v) = - inner ℝ (spinXLinear v) v := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, ← tsum_neg]
  apply tsum_congr
  intro q
  simp only [spinX_at, spinZ_at, Real.inner_apply, spinSign_flip]
  calc
    _ = -(spinSign q)^2 * (v q * v (flipEquiv q)) := by ring
    _ = _ := by rw [spinSign_sq]; ring

theorem rawH_spin_bracket (Ω : L → ℝ) (Γ : ℝ) (g : L → ℝ) :
    bracket (rawHamiltonian Ω Γ g) rawZ = (-2 * Γ) • (rawX * rawZ) := by
  rw [rawHamiltonian, bracket_add_left, bracket_add_left, bracket_smul_left]
  have hdiag : bracket (rawDiag (energy Ω)) rawZ = 0 := by
    ext u q
    change energy Ω q * (spinSign q * u q) - spinSign q * (energy Ω q * u q) = 0
    ring
  have hinter : bracket (∑ j, g j • (rawZ * rawSum j)) rawZ = 0 := by
    change bracketLeft rawZ _ = _
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro j _
    change bracket (g j • (rawZ * rawSum j)) rawZ = 0
    have h := (z_bracket j).1
    have h' : bracket (rawSum j) rawZ = 0 := by
      unfold bracket at h ⊢
      exact (sub_eq_zero.mpr (sub_eq_zero.mp h).symm)
    rw [bracket_smul_left, bracket_mul_left, h', mul_zero, bracket, sub_self, zero_mul, add_zero, smul_zero]
  rw [hdiag, hinter, zero_add, add_zero]
  ext u q
  change (-Γ) * (spinSign (flipEquiv q) * u (flipEquiv q) -
    spinSign q * u (flipEquiv q)) =
      (-2 * Γ) * (spinSign (flipEquiv q) * u (flipEquiv q))
  rw [spinSign_flip]
  ring

/-- Exact finite oscillator spin f-sum rule, independent of all cutoff
frequencies and strengths: integral of the positive transition energy equals
twice transverse field times the actual ground spin-flip expectation. -/
theorem original_spin_first_moment {I : Type*} (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j)
    (Γ : ℝ) (g : L → ℝ) (b : HilbertBasis I ℝ (Fock L)) (ell : I → ℝ)
    (u : I → bathDomain Ω) (hu : ∀ i, (u i : Fock L) = b i)
    (he : ∀ i, coupled Ω hΩ Γ g (u i) = ell i • b i) (i₀ : I) :
    let a (i : I) := fockEntry Ω hΩ b u none i₀ i
    let m (i : I) := (ell i-ell i₀) * (a i)^2
    Summable m ∧ (∑' i, m i) =
      2 * Γ * inner ℝ (spinXLinear (b i₀)) (b i₀) ∧
      (∑' i, m i) ≤ 2 * |Γ| := by
  classical
  dsimp only
  let a (i : I) := fockEntry Ω hΩ b u none i₀ i
  have hE (i : I) : coupled Ω hΩ Γ g (u i) = ell i • (u i : Fock L) := (hu i).symm ▸ he i
  have hp := original_eigenvector_all_half_powers Ω hΩ Γ g (ell i₀) (u i₀) (hE i₀) 3
  let v := powerTwoInDomain Ω hΩ (rawZ (u i₀).1) (rawObserved_power Ω none hp)
  have hv : v.1 = spinZ (u i₀ : Fock L) :=
    lp.ext (funext (rawObserved_exact Ω hΩ none (u i₀)))
  let V := (-2 * Γ) • spinXLinear (spinZ (u i₀ : Fock L))
  have hV : V = coupled Ω hΩ Γ g v - ell i₀ • v.1 := by
    have hh := comm_against_eigen Ω hΩ Γ g (ell i₀) (u i₀) v (hE i₀) rawZ rfl
    rw [rawH_spin_bracket] at hh
    exact lp.ext hh
  have hVb (i : I) : inner ℝ V (b i) = (ell i-ell i₀) * a i := by
    rw [hV]
    have h := inner_comm_shift Ω hΩ Γ g (ell i₀) (ell i) v (u i) (hE i)
    rw [hu i] at h
    calc
      _ = (ell i-ell i₀) * inner ℝ (v : Fock L) (b i) := h
      _ = _ := by rw [hv, real_inner_comm]; rfl
  have hZb (i : I) : inner ℝ (b i) (spinZ (u i₀ : Fock L)) = a i := rfl
  have hs := b.summable_inner_mul_inner V (spinZ (u i₀ : Fock L))
  have hSum := b.tsum_inner_mul_inner V (spinZ (u i₀ : Fock L))
  simp_rw [hVb,hZb] at hs hSum
  have hterm (i : I) : ((ell i-ell i₀)*a i)*a i = (ell i-ell i₀)*(a i)^2 := by ring
  simp_rw [hterm] at hs hSum
  have hex : (∑' i, (ell i-ell i₀)*(a i)^2) =
      2*Γ*inner ℝ (spinXLinear (b i₀)) (b i₀) := by
    rw [hSum]
    dsimp only [V]
    rw [inner_smul_left, RCLike.conj_to_real, flip_z_inner_flip, hu i₀]
    ring
  have hn : |inner ℝ (spinXLinear (b i₀)) (b i₀)| ≤ 1 := by
    have h := abs_real_inner_le_norm (spinXLinear (b i₀)) (b i₀)
    change |inner ℝ (spinXLinear (b i₀)) (b i₀)| ≤ ‖spinFlipVector (b i₀)‖ * ‖b i₀‖ at h
    simpa only [spinFlipVector_norm, b.orthonormal.1 i₀, mul_one] using h
  refine ⟨hs, hex, ?_⟩
  rw [hex]
  calc
    _ ≤ |2*Γ*inner ℝ (spinXLinear (b i₀)) (b i₀)| := le_abs_self _
    _ = 2 * |Γ| * |inner ℝ (spinXLinear (b i₀)) (b i₀)| := by simp [abs_mul]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hn (abs_nonneg Γ)]

end SKFock

#print axioms SKFock.rawH_spin_bracket
#print axioms SKFock.original_spin_first_moment
