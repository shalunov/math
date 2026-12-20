module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

namespace SKFock

open scoped BigOperators ENNReal

/-- True finite-mode occupation frame: there is no occupation cutoff. -/
abbrev Index (L : Type*) := Bool × (L → ℕ)

variable {L : Type*}

noncomputable def up [DecidableEq L] (j : L) (q : Index L) : Index L :=
  (q.1, Function.update q.2 j (q.2 j + 1))

noncomputable def down [DecidableEq L] (j : L) (q : Index L) : Index L :=
  (q.1, Function.update q.2 j (q.2 j - 1))

@[simp] theorem up_at [DecidableEq L] (j : L) (q : Index L) :
    (up j q).2 j = q.2 j + 1 := by simp [up]

@[simp] theorem down_at [DecidableEq L] (j : L) (q : Index L) :
    (down j q).2 j = q.2 j - 1 := by simp [down]

@[simp] theorem up_away [DecidableEq L] {j k : L} (h : k ≠ j) (q : Index L) :
    (up j q).2 k = q.2 k := by simp [up, Function.update_of_ne h]

@[simp] theorem down_away [DecidableEq L] {j k : L} (h : k ≠ j) (q : Index L) :
    (down j q).2 k = q.2 k := by simp [down, Function.update_of_ne h]

@[simp] theorem down_up [DecidableEq L] (j : L) (q : Index L) :
    down j (up j q) = q := by
  refine Prod.ext ?_ ?_
  · rfl
  funext k
  by_cases h : k = j
  · subst k
    simp
  · simp [h]

theorem up_down [DecidableEq L] (j : L) (q : Index L) (hq : 0 < q.2 j) :
    up j (down j q) = q := by
  refine Prod.ext ?_ ?_
  · rfl
  funext k
  by_cases h : k = j
  · subst k
    simpa using Nat.sub_add_cancel (show 1 ≤ q.2 j by omega)
  · simp [h]

theorem up_injective [DecidableEq L] (j : L) : Function.Injective (up j) :=
  Function.LeftInverse.injective (down_up j)

noncomputable def successorEquiv [DecidableEq L] (j : L) :
    Index L ≃ {q : Index L // 0 < q.2 j} where
  toFun q := ⟨up j q, by simp⟩
  invFun q := down j q
  left_inv := down_up j
  right_inv q := Subtype.ext (up_down j q q.property)

/-- Pointwise coefficient action of the genuine annihilator, including at vacuum. -/
noncomputable def lower [DecidableEq L] (j : L) (u : Index L → ℝ) (q : Index L) : ℝ :=
  Real.sqrt ((q.2 j : ℝ) + 1) * u (up j q)

/-- Pointwise coefficient action of the genuine creator. -/
noncomputable def raise [DecidableEq L] (j : L) (u : Index L → ℝ) (q : Index L) : ℝ :=
  if 0 < q.2 j then Real.sqrt (q.2 j : ℝ) * u (down j q) else 0

@[simp] theorem raise_at_up [DecidableEq L] (j : L) (u : Index L → ℝ) (q : Index L) :
    raise j u (up j q) = Real.sqrt ((q.2 j : ℝ) + 1) * u q := by
  simp [raise]

theorem lower_raise_exact [DecidableEq L] (j : L) (u : Index L → ℝ) (q : Index L) :
    lower j (raise j u) q = ((q.2 j : ℝ) + 1) * u q := by
  rw [lower, raise_at_up, ← mul_assoc, Real.mul_self_sqrt (by positivity)]

theorem raise_lower_exact [DecidableEq L] (j : L) (u : Index L → ℝ) (q : Index L) :
    raise j (lower j u) q = (q.2 j : ℝ) * u q := by
  by_cases h : 0 < q.2 j
  · have hn : 1 ≤ q.2 j := by omega
    simp only [raise, if_pos h, lower, up_down j q h, down_at]
    rw [Nat.cast_sub hn, Nat.cast_one, sub_add_cancel, ← mul_assoc,
      Real.mul_self_sqrt (by positivity)]
  · have hz : q.2 j = 0 := by omega
    simp [raise, hz]

/-- The vacuum gives the usual CCR, with no artificial top-level term. -/
theorem canonical_commutator [DecidableEq L] (j : L) (u : Index L → ℝ) (q : Index L) :
    lower j (raise j u) q - raise j (lower j u) q = u q := by
  rw [lower_raise_exact, raise_lower_exact]
  ring

variable [Fintype L]

/-- The normal-ordered bath energy in the exact article, not shifted by a zero-point term. -/
noncomputable def energy (Ω : L → ℝ) (q : Index L) : ℝ :=
  ∑ j, Ω j * (q.2 j : ℝ)

noncomputable def number (q : Index L) : ℝ :=
  ∑ j, (q.2 j : ℝ)

theorem number_nonneg (q : Index L) : 0 ≤ number q :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem occupation_le_number (q : Index L) (j : L) : (q.2 j : ℝ) ≤ number q := by
  classical
  exact Finset.single_le_sum (fun k _ => Nat.cast_nonneg (q.2 k)) (Finset.mem_univ j)

theorem energy_nonneg (Ω : L → ℝ) (hΩ : ∀ j, 0 ≤ Ω j) (q : Index L) :
    0 ≤ energy Ω q :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hΩ j) (Nat.cast_nonneg _)

theorem occupation_mul_le_energy (Ω : L → ℝ) (hΩ : ∀ j, 0 ≤ Ω j)
    (q : Index L) (j : L) : Ω j * (q.2 j : ℝ) ≤ energy Ω q := by
  classical
  exact Finset.single_le_sum (fun k _ => mul_nonneg (hΩ k) (Nat.cast_nonneg _))
    (Finset.mem_univ j)

theorem number_mul_le_energy (Ω : L → ℝ) (δ : ℝ) (hδ : ∀ j, δ ≤ Ω j)
    (q : Index L) : δ * number q ≤ energy Ω q := by
  rw [number, energy, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hδ j) (Nat.cast_nonneg _)

theorem energy_le_number_mul (Ω : L → ℝ) (M : ℝ) (hM : ∀ j, Ω j ≤ M)
    (q : Index L) : energy Ω q ≤ M * number q := by
  rw [number, energy, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hM j) (Nat.cast_nonneg _)

theorem energy_up [DecidableEq L] (Ω : L → ℝ) (q : Index L) (j : L) :
    energy Ω (up j q) = energy Ω q + Ω j := by
  rw [energy, energy, ← Finset.sum_erase_add _ _ (Finset.mem_univ j),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  rw [show (∑ k ∈ Finset.univ.erase j, Ω k * ((up j q).2 k : ℝ)) =
    ∑ k ∈ Finset.univ.erase j, Ω k * (q.2 k : ℝ) by
      apply Finset.sum_congr rfl
      intro k hk
      rw [up_away (Finset.mem_erase.mp hk).1]]
  simp only [up_at, Nat.cast_add, Nat.cast_one]
  ring

theorem energy_down [DecidableEq L] (Ω : L → ℝ) (q : Index L) (j : L)
    (hq : 0 < q.2 j) : energy Ω (down j q) = energy Ω q - Ω j := by
  have h := energy_up Ω (down j q) j
  rw [up_down j q hq] at h
  linarith

@[simp] theorem number_up [DecidableEq L] (q : Index L) (j : L) :
    number (up j q) = number q + 1 := by
  simpa [energy, number] using energy_up (fun _ : L => (1 : ℝ)) q j

theorem number_down [DecidableEq L] (q : Index L) (j : L) (hq : 0 < q.2 j) :
    number (down j q) = number q - 1 := by
  simpa [energy, number] using energy_down (fun _ : L => (1 : ℝ)) q j hq

end SKFock

#print axioms SKFock.canonical_commutator
#print axioms SKFock.number_mul_le_energy
#print axioms SKFock.energy_le_number_mul
#print axioms SKFock.energy_up
#print axioms SKFock.energy_down
