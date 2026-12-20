module

public import SKFockDiagonal
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

@[expose] public section

namespace SKDiag

open SKFock

open scoped BigOperators ENNReal
open Filter

abbrev Seq (I : Type*) := lp (fun _ : I => ℝ) 2

variable {I : Type*}

theorem norm_sq_coordinates (u : Seq I) : ‖u‖^2 = ∑' i, (u i)^2 := by
  simpa only [ENNReal.toReal_ofNat, ← Nat.cast_ofNat (R := ℝ) (n := 2), Real.rpow_natCast,
    Real.norm_eq_abs, sq_abs] using
    lp.norm_rpow_eq_tsum (by simp : 0 < (2 : ℝ≥0∞).toReal) u

theorem seq_square_summable (u : Seq I) : Summable (fun i => (u i)^2) :=
  (square_summable_iff _).2 (lp.memℓp u)


theorem diagonal_summable (a : I → ℝ) (C : ℝ) (h : ∀ i, |a i| ≤ C)
    (u : Seq I) : Summable (fun i => (a i * u i)^2) := by
  apply Summable.of_nonneg_of_le (f := fun i => C^2 * (u i)^2) (fun _ => sq_nonneg _)
  · intro i
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [← sq_abs (a i)]
    exact (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans (h i))).2 (h i)
  · exact (seq_square_summable u).mul_left _

noncomputable def diagonalVector (a : I → ℝ) (C : ℝ) (h : ∀ i, |a i| ≤ C)
    (u : Seq I) : Seq I :=
  ⟨fun i => a i * u i, (square_summable_iff _).mp (diagonal_summable a C h u)⟩

@[simp] theorem diagonalVector_at (a : I → ℝ) (C : ℝ) (h : ∀ i, |a i| ≤ C)
    (u : Seq I) (i : I) : diagonalVector a C h u i = a i * u i := rfl

theorem diagonalVector_norm_le (a : I → ℝ) (C : ℝ) (hC : 0 ≤ C) (h : ∀ i, |a i| ≤ C)
    (u : Seq I) : ‖diagonalVector a C h u‖ ≤ C * ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  rw [mul_pow, norm_sq_coordinates, norm_sq_coordinates, ← tsum_mul_left]
  simp only [diagonalVector_at]
  apply (diagonal_summable a C h u).tsum_le_tsum _ ((seq_square_summable u).mul_left _)
  intro i
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [← sq_abs (a i)]
  exact (sq_le_sq₀ (abs_nonneg _) hC).2 (h i)

noncomputable def diagonalLinear (a : I → ℝ) (C : ℝ) (h : ∀ i, |a i| ≤ C) :
    Seq I →ₗ[ℝ] Seq I where
  toFun := diagonalVector a C h
  map_add' u v := lp.ext (funext fun i => by
    change a i * (u i + v i) = a i * u i + a i * v i
    ring)
  map_smul' c u := lp.ext (funext fun i => by
    change a i * (c * u i) = c * (a i * u i)
    ring)

noncomputable def diagonal (a : I → ℝ) (C : ℝ) (hC : 0 ≤ C) (h : ∀ i, |a i| ≤ C) :
    Seq I →L[ℝ] Seq I :=
  (diagonalLinear a C h).mkContinuous C (diagonalVector_norm_le a C hC h)

@[simp] theorem diagonal_at (a : I → ℝ) (C : ℝ) (hC : 0 ≤ C) (h : ∀ i, |a i| ≤ C)
    (u : Seq I) (i : I) : diagonal a C hC h u i = a i * u i := rfl

theorem diagonal_opnorm_le (a : I → ℝ) (C : ℝ) (hC : 0 ≤ C) (h : ∀ i, |a i| ≤ C) :
    ‖diagonal a C hC h‖ ≤ C :=
  LinearMap.mkContinuous_norm_le (diagonalLinear a C h) hC (diagonalVector_norm_le a C hC h)


noncomputable def rankAt (a : I → ℝ) (i : I) : Seq I →L[ℝ] Seq I := by
  classical
  exact (lp.evalCLM (fun _ : I => ℝ) 2 (𝕜 := ℝ) i).smulRight (lp.single 2 i (a i))

theorem rankAt_compact (a : I → ℝ) (i : I) : IsCompactOperator (rankAt a i) := by
  classical
  change IsCompactOperator
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (lp.single (E := fun _ : I => ℝ) 2 i (a i)) ∘
      lp.evalCLM (fun _ : I => ℝ) 2 (𝕜 := ℝ) i)
  let T : ℝ →L[ℝ] Seq I := (ContinuousLinearMap.id ℝ ℝ).smulRight (lp.single 2 i (a i))
  exact (isCompactOperator_of_locallyCompactSpace_rng T).comp_clm _

theorem finite_sum_compact {J : Type*} (T : J → Seq I →L[ℝ] Seq I) (s : Finset J)
    (h : ∀ i ∈ s, IsCompactOperator (T i)) : IsCompactOperator (⇑(∑ i ∈ s, T i) : Seq I → Seq I) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty]
    exact isCompactOperator_zero
  | @insert i s his ih =>
    rw [Finset.sum_insert his]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem truncation_at (a : I → ℝ) (s : Finset (I)) (u : Seq I) (i : I) :
    ((∑ q ∈ s, rankAt a q) u : Seq I) i = (by classical exact if i ∈ s then a i * u i else 0) := by
  classical
  rw [sum_apply]
  change (lp.evalₗ (fun _ : I => ℝ) 2 (𝕜 := ℝ) i)
    (∑ q ∈ s, rankAt a q u) = _
  rw [map_sum]
  by_cases hi : i ∈ s
  · rw [if_pos hi, Finset.sum_eq_single_of_mem i hi]
    · simp [rankAt, lp.evalₗ_apply, lp.evalCLM, mul_comm]
    · intro q _ hq
      change u q * ((lp.single 2 q (a q) : Seq I) i) = 0
      rw [lp.single_apply_ne _ _ _ hq.symm, mul_zero]
  · rw [if_neg hi]
    apply Finset.sum_eq_zero
    intro q hq
    have hqi : i ≠ q := by
      intro e
      exact hi (e ▸ hq)
    change u q * ((lp.single 2 q (a q) : Seq I) i) = 0
    rw [lp.single_apply_ne _ _ _ hqi, mul_zero]
 
theorem compact_diagonal_of_finite_superlevel (a : I → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ i, |a i| ≤ C) (hs : ∀ ε > 0, {i | ε < |a i|}.Finite) :
    IsCompactOperator (diagonal a C hC h) := by
  classical
  let s : ℕ → Finset (I) := fun n =>
    (hs (1 / ((n : ℝ) + 1)) (by positivity)).toFinset
  let A : ℕ → Seq I →L[ℝ] Seq I := fun n => ∑ i ∈ s n, rankAt a i
  refine isCompactOperator_of_tendsto (l := atTop) (F := A) ?_
    (Eventually.of_forall fun n => finite_sum_compact (rankAt a) (s n) fun i _ => rankAt_compact a i)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn => ?_⟩
  have hsmall : 1 / ((n : ℝ) + 1) < ε := by
    have hh : 1 / ε < (n : ℝ) + 1 := by exact lt_of_lt_of_le hN (by exact_mod_cast (show N ≤ n + 1 by omega))
    apply (div_lt_iff₀ (by positivity)).2
    have hh' := (div_lt_iff₀ hε).1 hh
    linarith
  let b : I → ℝ := fun q => if q ∈ s n then 0 else -a q
  have hb (q : I) : |b q| ≤ 1 / ((n : ℝ) + 1) := by
    by_cases hq : q ∈ s n
    · simp [b, hq]
      positivity
    · have hle : ¬ 1 / ((n : ℝ) + 1) < |a q| := fun hh => hq (by simpa [s] using hh)
      simpa [b, hq] using le_of_not_gt hle
  have heq : A n - diagonal a C hC h =
      diagonal b (1 / ((n : ℝ) + 1)) (by positivity) hb := by
    ext u q
    change (A n u : Seq I) q - (diagonal a C hC h u : Seq I) q = _
    rw [diagonal_at, diagonal_at]
    have hq := truncation_at a (s n) u q
    change (A n u : Seq I) q = _ at hq
    rw [hq]
    by_cases hmem : q ∈ s n
    · simp [b, hmem]
    · simp [b, hmem]
  rw [dist_eq_norm, heq]
  exact lt_of_le_of_lt (diagonal_opnorm_le b _ (by positivity) hb) hsmall

theorem diagonal_symm (a : I → ℝ) (C : ℝ) (hC : 0 ≤ C) (ha : ∀ i, |a i| ≤ C) :
    (diagonal a C hC ha).toLinearMap.IsSymmetric := by
  intro u v
  change inner ℝ (diagonal a C hC ha u) v = inner ℝ u (diagonal a C hC ha v)
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  rw [diagonal_at, diagonal_at, Real.inner_apply, Real.inner_apply]
  ring

end SKDiag

#print axioms SKDiag.compact_diagonal_of_finite_superlevel
#print axioms SKDiag.diagonal_symm
