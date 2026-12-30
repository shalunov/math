import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Simultaneous selection for the coding schedule. The width and the list
can be chosen in common over a finite set of parent states at each depth. -/
open Filter MeasureTheory
open scoped InnerProductSpace Topology
noncomputable section
namespace FirstJump.Coding

abbrev Word (j : ℕ) := Fin j → Bool

structure Block where
  width : ℕ
  positive : 1 ≤ width
  pick : Word width → ℕ
  inj : Function.Injective pick

def avg {E : Type*} [AddCommMonoid E] [SMul ℝ E] {j : ℕ} (f : Word j → E) : E :=
  ((2 : ℝ)^j)⁻¹ • ∑ w, f w

@[simp] theorem card_word (j : ℕ) : Fintype.card (Word j) = 2^j := by
  simp [Word]

section Hilbert
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {I : Type*} [Finite I]

/-- Choose distinct indices simultaneously for all rows, including the
uniform tail in the level variable. -/
theorem choose_indices (f : I → ℕ → ℕ → V) {δ : ℝ}
    (h : ∀ i k, ∀ᶠ l in atTop, ∀ n ≥ 1, |⟪f i n l, f i n k⟫_ℝ| ≤ δ)
    (N : ℕ) :
    ∃ s : Finset ℕ, s.card = N ∧ ∀ i n, 1 ≤ n → ∀ a ∈ s, ∀ b ∈ s, a ≠ b →
      |⟪f i n a, f i n b⟫_ℝ| ≤ δ := by
  induction N with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ N ih =>
    obtain ⟨s, sz, hp⟩ := ih
    have all : ∀ᶠ l in atTop, ∀ i, ∀ k ∈ s, ∀ n ≥ 1, |⟪f i n l, f i n k⟫_ℝ| ≤ δ :=
      eventually_all.mpr fun i => (eventually_all_finset s).mpr fun k _ => h i k
    obtain ⟨l, hl, fresh⟩ := (all.and (eventually_gt_atTop (s.sup id))).exists
    have out : l ∉ s := fun m => (not_le.mpr fresh) (Finset.le_sup (f := id) m)
    refine ⟨insert l s, by rw [Finset.card_insert_of_notMem out, sz], ?_⟩
    intro i n hn a ha b hb ne
    rcases Finset.mem_insert.mp ha with rfl|ha₁ <;> rcases Finset.mem_insert.mp hb with rfl|hb
    · exact (ne rfl).elim
    · exact hl i b hb n hn
    · rw [real_inner_comm]
      exact hl i a ha₁ n hn
    · exact hp i n hn a ha₁ b hb ne

theorem avg_sq_le {j : ℕ} (u : Word j → V)
    (bd : ∀ w, ‖u w‖ ≤ 1)
    (cross : ∀ a b, a ≠ b → |⟪u a, u b⟫_ℝ| ≤ ((2:ℝ)^j)⁻¹) :
    ‖avg u‖ ^ 2 ≤ 2 * ((2:ℝ)^j)⁻¹ := by
  classical
  have row (a : Word j) : ∑ b, ⟪u a, u b⟫_ℝ ≤ 2 := by
    calc
      _ ≤ ∑ b : Word j, ((if b = a then (1:ℝ) else 0) + ((2:ℝ)^j)⁻¹) := by
        refine Finset.sum_le_sum fun b _ => ?_
        by_cases h : b = a
        · subst b
          rw [ite_eq_left rfl, real_inner_self_eq_norm_sq]
          have : 0 ≤ ((2:ℝ)^j)⁻¹ := by positivity
          nlinarith [bd a, norm_nonneg (u a)]
        · rw [ite_eq_right h, zero_add]
          exact (le_abs_self _).trans (cross _ _ (Ne.symm h))
      _ = 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
          Finset.sum_const, Finset.card_univ, card_word, nsmul_eq_mul, Nat.cast_pow,
          Nat.cast_ofNat, mul_inv_cancel₀ (by positivity)]
        norm_num
  have total : ‖∑ a, u a‖ ^ 2 ≤ (2 : ℝ)^j * 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum]
    exact (Finset.sum_le_sum (fun a _ => row a)).trans_eq (by simp)
  rw [avg, norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact (mul_le_mul_of_nonneg_left total (sq_nonneg _)).trans_eq (by field_simp)

theorem simultaneous (f : I → ℕ → ℕ → V)
    (bd : ∀ i n, 1 ≤ n → ∀ l, ‖f i n l‖ ≤ 1)
    (h : ∀ δ : ℝ, 0 < δ → ∀ i k, ∀ᶠ l in atTop, ∀ n ≥ 1, |⟪f i n l, f i n k⟫_ℝ| ≤ δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Block, ∀ i n, 1 ≤ n → ‖avg (fun w => f i n (B.pick w))‖ ≤ ε := by
  have lim := tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)
  obtain ⟨j, hj, large⟩ := ((eventually_ge_atTop 1).and
    (lim.eventually (eventually_ge_atTop (2 / ε^2)))).exists
  obtain ⟨s, sz, good⟩ := choose_indices f (h ((2:ℝ)^j)⁻¹ (by positivity)) (2^j)
  let e : Word j ≃ ↥s := Fintype.equivOfCardEq (by simp [sz])
  let B : Block := ⟨j, hj, fun w => ↑(e w), Subtype.val_injective.comp e.injective⟩
  refine ⟨B, fun i n hn => ?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) hε.le).mp
  refine (avg_sq_le _ (fun _ => bd i n hn _) (fun a b ne =>
    good i n hn _ (e a).property _ (e b).property (B.inj.ne ne))).trans ?_
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_comm]
  exact (div_le_iff₀ (by positivity)).mp large
end Hilbert
end FirstJump.Coding
