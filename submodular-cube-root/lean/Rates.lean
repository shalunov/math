import CubeRootModel
import Solution.Parameters

/-!
# From finite matroid obstructions to the three asymptotic rates

The dimension threshold may depend on the polynomial bound. In the
coverage case the exponent of the number of independent labels is fixed
at five. Sketches allow every bit string of length at most the budget.
-/

namespace CubeRoot
open Cube.Labels

/-- The ranks used for the obstructions satisfy the finite rank axioms. -/
theorem rankValue_rank {n : ℕ} (M : Matroid (Fin n)) : Rank (rankValue M) := by
  have ht := rank_target M
  refine ⟨⟨ht.empty, fun _ _ h => ht.mono h, ht.submod⟩, fun A => ?_⟩
  refine ⟨(M.eRk (A : Set (Fin n))).toNat, ?_, rfl⟩
  simpa using ENat.toNat_le_toNat (M.eRk_le_encard (A : Set (Fin n))) (by simp)

/-- Separate the constant in the finite obstruction from its dimension term. -/
theorem rate_of_cutoff {hard : ℕ → ℝ → Prop} (D K : ℕ) (hD : 5 ≤ D)
    (h : ∀ {n : ℕ} {a : ℝ}, (100000*D)^2 ≤ n → K ≤ n →
      1 ≤ a → a < obstruction n D → hard n a) : AtRate hard := by
  have hD' : 0 < D := by omega
  refine ⟨root (1 / (2097152 * D)), by unfold root; positivity,
    max 2 (max ((100000*D)^2) K), le_max_left _ _, ?_⟩
  intro n hn a ha hlt
  obtain ⟨hn2, hn'⟩ := max_le_iff.mp hn
  obtain ⟨hnD, hnK⟩ := max_le_iff.mp hn'
  refine h hnD hnK ha (hlt.trans_eq ?_)
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega))
  unfold root obstruction
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  ring

/-- One additional power of n absorbs all constants from the polynomial,
including those from the shift n+1 and the factor four. -/
theorem polynomial_rate {hard : ℕ → ℕ → ℝ → Prop}
    (h : ∀ {n D b : ℕ} {a : ℝ}, 5 ≤ D → (100000*D)^2 ≤ n →
      4*b ≤ n^D → 1 ≤ a → a < obstruction n D → hard n b a)
    (p : ℕ → ℕ) (hp : PolynomialBound p) : AtRate (fun n => hard n (p n)) := by
  obtain ⟨C, d, hC⟩ := hp
  apply rate_of_cutoff (d + 5) (4 * C * 2^d) (by omega)
  intro n a hn hK ha hlt
  refine h (D := d + 5) (by omega) hn ?_ ha hlt
  have hn1 : 1 ≤ n := by
    have hd : 1 ≤ 100000 * (d+5) := by omega
    exact (show 1 ≤ (100000 * (d+5))^2 by simpa using Nat.pow_le_pow_left hd 2).trans hn
  calc
    4 * p n ≤ 4 * (C * (2*n)^d) :=
      Nat.mul_le_mul_left _ ((hC n).trans
        (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) d)))
    _ = 4 * C * 2^d * n^d := by rw [mul_pow]; ring
    _ ≤ n * n^d := Nat.mul_le_mul_right _ hK
    _ = n^(d+1) := by rw [pow_succ, mul_comm]
    _ ≤ n^(d+5) := Nat.pow_le_pow_right hn1 (by omega)

private theorem cover_as_sum {n : ℕ} (w : X n → ℝ) (A : X n) :
    Cube.coverage w A = cover w A := by
  apply Finset.sum_congr rfl
  intro E _
  by_cases h : Disjoint A E
  · simp [Cube.hit, ← Finset.not_disjoint_iff_nonempty_inter, h]
  · simp [Cube.hit, ← Finset.not_disjoint_iff_nonempty_inter, h]

theorem coverage_rate : AtRate HardCoverage := by
  apply rate_of_cutoff 5 0 (by decide)
  intro n a hn _ _ ha
  obtain ⟨_, ⟨M, _, ht, hno⟩, _⟩ := matroid_lower (Fin n) (Fin (n^5))
    (Fintype.card_fin _) (Fintype.card_fin _) (le_refl 5) hn
  refine ⟨rankValue M, rankValue_rank M, fun w hw hfit => hno ⟨w, hw, fun A => ?_⟩⟩
  rw [cover_as_sum]
  exact ⟨(hfit A).1, (hfit A).2.trans (mul_le_mul_of_nonneg_right ha.le (ht.nn A))⟩

/-- Pair the length with a padded string so that short strings are also
available to the decoder, even when they have the same padding. -/
private abbrev Messages (b : ℕ) := Fin (b+1) × (Fin b → Bool)

private def bitsOf {b : ℕ} (c : Messages b) := (List.ofFn c.2).take c.1.val

private lemma bitsOf_surj {b : ℕ} (xs : List Bool) (hx : xs.length ≤ b) :
    ∃ c : Messages b, bitsOf c = xs := by
  refine ⟨(⟨xs.length, by omega⟩, fun i => xs[i.val]?.getD false), ?_⟩
  apply List.ext_getElem
  · simp [bitsOf, Nat.min_eq_left hx]
  · intro i _ hi
    simp [bitsOf, List.getElem?_eq_getElem hi]

private lemma messages_card {b m : ℕ} (hm : 0 < m) (hb : 4*b ≤ m) :
    Fintype.card (Messages b) < 2^m := by
  simp only [Messages, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
  calc
    (b+1) * 2^b ≤ 2^b * 2^b := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
    _ = 2^(b+b) := (pow_add _ _ _).symm
    _ < 2^m := Nat.pow_lt_pow_right (by decide) (by omega)

/-- Every bounded description length fails for some rank function at the
finite obstruction scale. No restriction is placed on decoding time. -/
theorem sketch_finite {n D b : ℕ} {a : ℝ} (hD : 5 ≤ D) (hn : (100000*D)^2 ≤ n)
    (hb : 4*b ≤ n^D) (ha : 1 ≤ a) (hlt : a < obstruction n D) :
    HardSketch n b a := by
  intro decode
  obtain ⟨A, _, hs, _⟩ := matroid_lower (Fin n) (Fin (n^D))
    (Fintype.card_fin _) (Fintype.card_fin _) hD hn
  have hn0 : 0 < n := by
    have hD0 : 0 < D := by omega
    exact lt_of_lt_of_le (by positivity) hn
  by_contra! h
  apply (messages_card (pow_pos hn0 D) hb).not_ge
  apply hs (Messages b) (fun c i => decode (bitsOf c) (A i))
  intro M _
  obtain ⟨xs, hx, hgood⟩ := h (rankValue M) (rankValue_rank M)
  obtain ⟨c, hc⟩ := bitsOf_surj xs hx
  refine ⟨c, fun i => ?_⟩
  change decode (bitsOf c) (A i) ≤ rankValue M (A i) ∧
    rankValue M (A i) ≤ obstruction n D * decode (bitsOf c) (A i)
  rw [hc]
  obtain ⟨hl, hu⟩ := hgood (A i)
  have hnonneg : 0 ≤ decode xs (A i) :=
    nonneg_of_mul_nonneg_right (((rank_target M).nn _).trans hu) (by linarith : 0 < a)
  exact ⟨hl, hu.trans (mul_le_mul_of_nonneg_right hlt.le hnonneg)⟩

theorem sketch_rate (p : ℕ → ℕ) (hp : PolynomialBound p) :
    AtRate (fun n => HardSketch n (p n)) :=
  polynomial_rate sketch_finite p hp

end CubeRoot
