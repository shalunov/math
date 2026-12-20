module

public import SKFockRelative
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

@[expose] public section

namespace SKFock

open scoped BigOperators ENNReal
open Filter

variable {L : Type*}

theorem diagonal_summable (a : Index L → ℝ) (C : ℝ) (h : ∀ i, |a i| ≤ C)
    (u : Fock L) : Summable (fun i => (a i * u i)^2) := by
  apply Summable.of_nonneg_of_le (f := fun i => C^2 * (u i)^2) (fun _ => sq_nonneg _)
  · intro i
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [← sq_abs (a i)]
    exact (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans (h i))).2 (h i)
  · exact (square_summable u).mul_left _

noncomputable def diagonalVector (a : Index L → ℝ) (C : ℝ) (h : ∀ i, |a i| ≤ C)
    (u : Fock L) : Fock L :=
  ⟨fun i => a i * u i, (square_summable_iff _).mp (diagonal_summable a C h u)⟩

@[simp] theorem diagonalVector_at (a : Index L → ℝ) (C : ℝ) (h : ∀ i, |a i| ≤ C)
    (u : Fock L) (i : Index L) : diagonalVector a C h u i = a i * u i := rfl

theorem diagonalVector_norm_le (a : Index L → ℝ) (C : ℝ) (hC : 0 ≤ C) (h : ∀ i, |a i| ≤ C)
    (u : Fock L) : ‖diagonalVector a C h u‖ ≤ C * ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  rw [mul_pow, norm_sq_occupation, norm_sq_occupation, ← tsum_mul_left]
  simp only [diagonalVector_at]
  apply (diagonal_summable a C h u).tsum_le_tsum _ ((square_summable u).mul_left _)
  intro i
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [← sq_abs (a i)]
  exact (sq_le_sq₀ (abs_nonneg _) hC).2 (h i)

noncomputable def diagonalLinear (a : Index L → ℝ) (C : ℝ) (h : ∀ i, |a i| ≤ C) :
    Fock L →ₗ[ℝ] Fock L where
  toFun := diagonalVector a C h
  map_add' u v := lp.ext (funext fun i => by
    change a i * (u i + v i) = a i * u i + a i * v i
    ring)
  map_smul' c u := lp.ext (funext fun i => by
    change a i * (c * u i) = c * (a i * u i)
    ring)

noncomputable def diagonal (a : Index L → ℝ) (C : ℝ) (hC : 0 ≤ C) (h : ∀ i, |a i| ≤ C) :
    Fock L →L[ℝ] Fock L :=
  (diagonalLinear a C h).mkContinuous C (diagonalVector_norm_le a C hC h)

@[simp] theorem diagonal_at (a : Index L → ℝ) (C : ℝ) (hC : 0 ≤ C) (h : ∀ i, |a i| ≤ C)
    (u : Fock L) (i : Index L) : diagonal a C hC h u i = a i * u i := rfl

theorem diagonal_opnorm_le (a : Index L → ℝ) (C : ℝ) (hC : 0 ≤ C) (h : ∀ i, |a i| ≤ C) :
    ‖diagonal a C hC h‖ ≤ C :=
  LinearMap.mkContinuous_norm_le (diagonalLinear a C h) hC (diagonalVector_norm_le a C hC h)

instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

noncomputable def rankAt (a : Index L → ℝ) (i : Index L) : Fock L →L[ℝ] Fock L := by
  classical
  exact (lp.evalCLM (fun _ : Index L => ℝ) 2 (𝕜 := ℝ) i).smulRight (lp.single 2 i (a i))

theorem rankAt_compact (a : Index L → ℝ) (i : Index L) : IsCompactOperator (rankAt a i) := by
  classical
  change IsCompactOperator
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (lp.single (E := fun _ : Index L => ℝ) 2 i (a i)) ∘
      lp.evalCLM (fun _ : Index L => ℝ) 2 (𝕜 := ℝ) i)
  let T : ℝ →L[ℝ] Fock L := (ContinuousLinearMap.id ℝ ℝ).smulRight (lp.single 2 i (a i))
  exact (isCompactOperator_of_locallyCompactSpace_rng T).comp_clm _

theorem finite_sum_compact {I : Type*} (T : I → Fock L →L[ℝ] Fock L) (s : Finset I)
    (h : ∀ i ∈ s, IsCompactOperator (T i)) : IsCompactOperator (⇑(∑ i ∈ s, T i) : Fock L → Fock L) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty]
    exact isCompactOperator_zero
  | @insert i s his ih =>
    rw [Finset.sum_insert his]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem truncation_at (a : Index L → ℝ) (s : Finset (Index L)) (u : Fock L) (i : Index L) :
    ((∑ q ∈ s, rankAt a q) u : Fock L) i = (by classical exact if i ∈ s then a i * u i else 0) := by
  classical
  rw [sum_apply]
  change (lp.evalₗ (fun _ : Index L => ℝ) 2 (𝕜 := ℝ) i)
    (∑ q ∈ s, rankAt a q u) = _
  rw [map_sum]
  by_cases hi : i ∈ s
  · rw [if_pos hi, Finset.sum_eq_single_of_mem i hi]
    · simp [rankAt, lp.evalₗ_apply, lp.evalCLM, mul_comm]
    · intro q _ hq
      change u q * ((lp.single 2 q (a q) : Fock L) i) = 0
      rw [lp.single_apply_ne _ _ _ hq.symm, mul_zero]
  · rw [if_neg hi]
    apply Finset.sum_eq_zero
    intro q hq
    have hqi : i ≠ q := by
      intro e
      exact hi (e ▸ hq)
    change u q * ((lp.single 2 q (a q) : Fock L) i) = 0
    rw [lp.single_apply_ne _ _ _ hqi, mul_zero]
 
theorem compact_diagonal_of_finite_superlevel (a : Index L → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ i, |a i| ≤ C) (hs : ∀ ε > 0, {i | ε < |a i|}.Finite) :
    IsCompactOperator (diagonal a C hC h) := by
  classical
  let s : ℕ → Finset (Index L) := fun n =>
    (hs (1 / ((n : ℝ) + 1)) (by positivity)).toFinset
  let A : ℕ → Fock L →L[ℝ] Fock L := fun n => ∑ i ∈ s n, rankAt a i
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
  let b : Index L → ℝ := fun q => if q ∈ s n then 0 else -a q
  have hb (q : Index L) : |b q| ≤ 1 / ((n : ℝ) + 1) := by
    by_cases hq : q ∈ s n
    · simp [b, hq]
      positivity
    · have hle : ¬ 1 / ((n : ℝ) + 1) < |a q| := fun hh => hq (by simpa [s] using hh)
      simpa [b, hq] using le_of_not_gt hle
  have heq : A n - diagonal a C hC h =
      diagonal b (1 / ((n : ℝ) + 1)) (by positivity) hb := by
    ext u q
    change (A n u : Fock L) q - (diagonal a C hC h u : Fock L) q = _
    rw [diagonal_at, diagonal_at]
    have hq := truncation_at a (s n) u q
    change (A n u : Fock L) q = _ at hq
    rw [hq]
    by_cases hmem : q ∈ s n
    · simp [b, hmem]
    · simp [b, hmem]
  rw [dist_eq_norm, heq]
  exact lt_of_le_of_lt (diagonal_opnorm_le b _ (by positivity) hb) hsmall

variable [Fintype L]

theorem energy_sublevel_finite (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (T : ℝ) :
    {q : Index L | energy Ω q ≤ T}.Finite := by
  classical
  choose M hM using fun j : L => exists_nat_gt (T / Ω j)
  apply (Set.finite_univ.prod (Set.Finite.pi (fun j => Set.finite_Iic (M j)))).subset
  intro q hq
  change q.1 ∈ Set.univ ∧ q.2 ∈ Set.univ.pi (fun j => Set.Iic (M j))
  refine ⟨Set.mem_univ _, fun j _ => ?_⟩
  have hqn : (q.2 j : ℝ) ≤ T / Ω j := by
    apply (le_div_iff₀ (hΩ j)).2
    rw [mul_comm]
    exact (occupation_mul_le_energy Ω (fun j => (hΩ j).le) q j).trans hq
  exact_mod_cast (hqn.trans (hM j).le)

theorem free_coeff_bound (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (R : ℝ) (hR : 0 < R)
    (q : Index L) : |1 / (energy Ω q + R)| ≤ 1 / R := by
  have he := energy_nonneg Ω (fun j => (hΩ j).le) q
  rw [abs_of_nonneg (by positivity)]
  exact one_div_le_one_div_of_le hR (by linarith)

noncomputable def freeResolvent (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (R : ℝ) (hR : 0 < R) :
    Fock L →L[ℝ] Fock L :=
  diagonal (fun q => 1 / (energy Ω q + R)) (1 / R) (by positivity) (free_coeff_bound Ω hΩ R hR)

@[simp] theorem freeResolvent_at (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (R : ℝ) (hR : 0 < R)
    (u : Fock L) (q : Index L) : freeResolvent Ω hΩ R hR u q = freeMultiply Ω R u q := by
  unfold freeResolvent freeMultiply
  rw [diagonal_at]
  ring

theorem free_resolvent_compact (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (R : ℝ) (hR : 0 < R) :
    IsCompactOperator (freeResolvent Ω hΩ R hR) := by
  unfold freeResolvent
  apply compact_diagonal_of_finite_superlevel
  intro ε hε
  apply (energy_sublevel_finite Ω hΩ (1 / ε)).subset
  intro q hq
  have he := energy_nonneg Ω (fun j => (hΩ j).le) q
  have hh : 0 < energy Ω q + R := by positivity
  change ε < |1 / (energy Ω q + R)| at hq
  rw [abs_of_nonneg (by positivity)] at hq
  have hq' := (lt_div_iff₀ hh).1 hq
  apply (le_div_iff₀ hε).2
  nlinarith [mul_pos hε hR]

theorem free_resolvent_symmetric (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (R : ℝ) (hR : 0 < R) :
    (freeResolvent Ω hΩ R hR).toLinearMap.IsSymmetric := by
  intro u v
  change inner ℝ (freeResolvent Ω hΩ R hR u) v = inner ℝ u (freeResolvent Ω hΩ R hR v)
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro q
  rw [freeResolvent_at, freeResolvent_at, Real.inner_apply, Real.inner_apply]
  unfold freeMultiply
  ring

end SKFock

#print axioms SKFock.compact_diagonal_of_finite_superlevel
#print axioms SKFock.energy_sublevel_finite
#print axioms SKFock.free_resolvent_compact
#print axioms SKFock.free_resolvent_symmetric
