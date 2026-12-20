module

public import SKFockCoercivity
public import SKFockRealEigenbasis
public import SKFockGeometric

@[expose] public section

namespace SKFock

open scoped BigOperators ENNReal

/-- Jensen for this particular countable law via the exact exponential tangent.
No compactness or finite-volume limit is assumed. -/
theorem exp_mean_le_weighted {I : Type*} (w E : I → ℝ) (t : ℝ)
    (hw₀ : ∀ i, 0 ≤ w i) (hE₀ : ∀ i, 0 ≤ E i) (ht : 0 ≤ t)
    (hw : Summable w) (hE : Summable (fun i => E i * w i)) (hW : (∑' i, w i) = 1) :
    Real.exp (-t * (∑' i, E i * w i)) ≤ ∑' i, Real.exp (-t * E i) * w i := by
  let m := ∑' i, E i * w i
  let c := Real.exp (-t * m)
  have h1 : Summable (fun i => c * (w i - t * (E i * w i - m * w i))) :=
    (hw.sub ((hE.sub (hw.mul_left m)).mul_left t)).mul_left c
  have h2 : Summable (fun i => Real.exp (-t * E i) * w i) :=
    hw.of_nonneg_of_le (fun i => mul_nonneg (Real.exp_nonneg _) (hw₀ i))
      (fun i => by
        have hh : -t * E i ≤ 0 := by nlinarith [mul_nonneg ht (hE₀ i)]
        exact mul_le_of_le_one_left (hw₀ i) ((Real.exp_le_one_iff).2 hh))
  have heq : (∑' i, c * (w i - t * (E i * w i - m * w i))) = c := by
    rw [tsum_mul_left, hw.tsum_sub ((hE.sub (hw.mul_left m)).mul_left t), tsum_mul_left,
      hE.tsum_sub (hw.mul_left m), tsum_mul_left, hW, mul_one]
    change c * (1 - t * (m - m)) = c
    ring
  change c ≤ _
  rw [← heq]
  apply h1.tsum_le_tsum _ h2
  intro i
  have h := Real.add_one_le_exp (-t * (E i - m))
  have hc : 0 ≤ c * w i := mul_nonneg (Real.exp_nonneg _) (hw₀ i)
  calc
    _ = ((-t * (E i - m)) + 1) * (c * w i) := by ring
    _ ≤ Real.exp (-t * (E i - m)) * (c * w i) := mul_le_mul_of_nonneg_right h hc
    _ = _ := by
      rw [← mul_assoc, show c = Real.exp (-t * m) from rfl, ← Real.exp_add]
      congr 2
      ring

variable {L : Type*} [Fintype L]

theorem occupation_mode_parseval {I : Type*} (b : HilbertBasis I ℝ (Fock L)) (q : Index L) :
    Summable (fun i => ((b i) q)^2) ∧ (∑' i, ((b i) q)^2) = 1 := by
  classical
  let x : Fock L := lp.single 2 q 1
  have hx (i : I) : b.repr x i = (b i) q := by
    rw [b.repr_apply_apply]
    simp [x, lp.inner_single_right]
  have hs := (square_summable_iff (b.repr x)).2 (lp.memℓp (b.repr x))
  have hn : ‖b.repr x‖ ^ 2 = ∑' i, (b.repr x i)^2 := by
    simpa only [ENNReal.toReal_ofNat, ← Nat.cast_ofNat (R := ℝ) (n := 2), Real.rpow_natCast,
      Real.norm_eq_abs, sq_abs] using
      lp.norm_rpow_eq_tsum (by simp : 0 < (2 : ℝ≥0∞).toReal) (b.repr x)
  simp only [hx] at hs hn
  rw [LinearIsometryEquiv.norm_map, show ‖x‖ = 1 by simp [x, lp.norm_single]] at hn
  exact ⟨hs, by linarith⟩

variable [DecidableEq L]

/-- Trace domination on the exact energy basis by a diagonal free Gibbs sum; the
finite-mode free sum is discharged separately by elementary geometric series. -/
theorem original_gibbs_summable_of_free {I : Type*} (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j)
    (Γ : ℝ) (g : L → ℝ) (b : HilbertBasis I ℝ (Fock L)) (ell : I → ℝ)
    (hb : ∀ i, ∃ u : bathDomain Ω, (u : Fock L) = b i ∧ coupled Ω hΩ Γ g u = ell i • b i)
    (β : ℝ) (hβ : 0 < β)
    (hf : Summable (fun q => Real.exp (-(β/2) * energy Ω q))) :
    Summable (fun i => Real.exp (-β * ell i)) := by
  classical
  let c := |Γ| + ∑ j, 2 * (g j)^2 / Ω j
  let f : Index L → ℝ := fun q => Real.exp (-(β/2) * energy Ω q)
  let w : I → Index L → ℝ := fun i q => ((b i) q)^2
  have hi (i : I) : Summable (fun q => f q * w i q) :=
    hf.of_nonneg_of_le (fun q => mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))
      (fun q => by
        have h : ‖(b i) q‖ ≤ 1 := by
          simpa only [b.orthonormal.1 i] using lp.norm_apply_le_norm (by simp : (2 : ℝ≥0∞) ≠ 0) (b i) q
        have hh : w i q ≤ 1 := by
          dsimp [w]
          rw [← sq_abs, ← Real.norm_eq_abs]
          simpa using (sq_le_sq₀ (norm_nonneg _) (zero_le_one : (0 : ℝ) ≤ 1)).2 h
        exact mul_le_of_le_one_right (Real.exp_nonneg _) hh)
  have he (i : I) : Real.exp (-β * ell i) ≤ Real.exp (β * c) * ∑' q, f q * w i q := by
    obtain ⟨u, hu, hH⟩ := hb i
    have hn : ‖(b i)‖ = 1 := b.orthonormal.1 i
    have hw : Summable (w i) := square_summable (b i)
    have hw1 : (∑' q, w i q) = 1 := by simpa [w, hn] using (norm_sq_occupation (b i)).symm
    have hform : Summable (fun q => energy Ω q * w i q) ∧
        (∑' q, energy Ω q * w i q) = inner ℝ (u : Fock L) (bathAction Ω u) := by
      have hsum := lp.hasSum_inner (𝕜 := ℝ) (u : Fock L) (bathAction Ω u)
      have hpoint (q : Index L) :
          inner ℝ (u.1 q) (bathAction Ω u q) = energy Ω q * w i q := by
        rw [Real.inner_apply]
        change (u.1 q) * (energy Ω q * u.1 q) = _
        simp_rw [w, ← hu]
        ring
      simp_rw [hpoint] at hsum
      exact ⟨hsum.summable, hsum.tsum_eq⟩
    have hmin := original_coercive Ω hΩ Γ g u
    rw [← hform.2, hu, hn, one_pow, mul_one, hH, inner_smul_right, real_inner_self_eq_norm_sq, hn,
      one_pow, mul_one] at hmin
    change 1/2 * (∑' q, energy Ω q * w i q) - c ≤ ell i at hmin
    have hj := exp_mean_le_weighted (w i) (energy Ω) (β/2) (fun _ => sq_nonneg _)
      (energy_nonneg Ω (fun j => (hΩ j).le)) (by positivity) hw hform.1 hw1
    calc
      _ ≤ Real.exp (β * c) * Real.exp (-(β/2) * (∑' q, energy Ω q * w i q)) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        nlinarith [mul_le_mul_of_nonneg_left hmin hβ.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left hj (Real.exp_nonneg _)
  apply summable_of_sum_le (c := Real.exp (β * c) * ∑' q, f q) (fun _ => Real.exp_nonneg _)
  intro s
  calc
    _ ≤ ∑ i ∈ s, Real.exp (β * c) * ∑' q, f q * w i q :=
      Finset.sum_le_sum fun i _ => he i
    _ = Real.exp (β * c) * ∑' q, f q * (∑ i ∈ s, w i q) := by
      rw [← Finset.mul_sum, ← Summable.tsum_finsetSum (fun i _ => hi i)]
      simp only [Finset.mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      have hle q : (∑ i ∈ s, w i q) ≤ 1 := by
        obtain ⟨hs, hsum⟩ := occupation_mode_parseval b q
        rw [← hsum]
        exact hs.sum_le_tsum s (fun _ _ => sq_nonneg _)
      have hnon q : 0 ≤ f q * (∑ i ∈ s, w i q) :=
        mul_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _)
      have hs q : f q * (∑ i ∈ s, w i q) ≤ f q :=
        mul_le_of_le_one_right (Real.exp_nonneg _) (hle q)
      exact (hf.of_nonneg_of_le hnon hs).tsum_le_tsum hs hf

theorem original_gibbs_summable {I : Type*} (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j)
    (Γ : ℝ) (g : L → ℝ) (b : HilbertBasis I ℝ (Fock L)) (ell : I → ℝ)
    (hb : ∀ i, ∃ u : bathDomain Ω, (u : Fock L) = b i ∧ coupled Ω hΩ Γ g u = ell i • b i)
    (β : ℝ) (hβ : 0 < β) : Summable (fun i => Real.exp (-β * ell i)) :=
  original_gibbs_summable_of_free Ω hΩ Γ g b ell hb β hβ
    (free_gibbs_summable Ω hΩ (β/2) (by positivity))

end SKFock

#print axioms SKFock.exp_mean_le_weighted
#print axioms SKFock.occupation_mode_parseval
#print axioms SKFock.original_gibbs_summable_of_free

#print axioms SKFock.original_gibbs_summable
