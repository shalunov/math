module

public import Paper3.Cells
@[expose] public section

noncomputable section
open MeasureTheory Finset
namespace Paper3
variable {n p : ℕ}

theorem iter_scale (V : Spin n → ℝ) (Γ : ℝ) (F : KernelCol n) (k : ℕ) (x : Spin n) (t : ℝ) :
    iter V Γ F k x t = Γ^k * iter V 1 F k x t := by
  induction k generalizing x t with
  | zero => simp [iter]
  | succ k ih =>
    simp only [iter,nextJump,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [ih]
    unfold edge
    ring

theorem ordered_coefficient (g : Couplings n p) (L Γ : ℝ) (k : ℕ) :
    orderedTerm L Γ g k = Γ^k / (2:ℝ)^n * ∑ x, loopTerm (U g) 1 L x x k := by
  unfold orderedTerm
  rw [sum_div,mul_sum]
  apply sum_congr rfl
  intro x _
  unfold loopTerm
  rw [iter_scale _ Γ]
  ring

/-- Ordered convolutions with the full potential weight and unit jump activity. -/
theorem chronological_step (V : Spin n → ℝ) (L : ℝ) (x y : Spin n) (k : ℕ) :
    loopTerm V 1 L x y (k+1) =
      ∫ s in (0:ℝ)..L, ∑ i, Real.exp ((L-s)*V x) * loopTerm V 1 s (flip i x) y k := by
  simp only [loopTerm,iter,nextJump,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [edge,one_mul,← mul_assoc,← Real.exp_add]
  congr 2
  ring

/-- Both entire sums are on the same jump-count scale. -/
theorem ordered_series (g : Couplings n p) {L Γ : ℝ} (hL : 0 ≤ L) (hΓ : 0 ≤ Γ) :
    HasSum (fun k : ℕ => Γ^k / (2:ℝ)^n * ∑ x, loopTerm (U g) 1 L x x k) (Z L Γ g) := by
  simp_rw [← ordered_coefficient]
  exact ordered_trace g hL hΓ

theorem cube_series (g : Couplings n p) {L Γ : ℝ} (hL : 0 ≤ L) (hΓ : 0 ≤ Γ) :
    HasSum (fun k : ℕ => Γ^k / (2:ℝ)^n * ∑ x, boxSum L g x k) (productTrace L Γ g) := by
  simp_rw [← product_coefficient g _ hL hΓ]
  exact product_decomposition g hL hΓ

def mismatch (L : ℝ) (g : Couplings n p) (k : ℕ) :=
  (∑ x, boxSum L g x k) - ∑ x, loopTerm (U g) 1 L x x k

theorem zero_match (g : Couplings n p) {L : ℝ} (hL : 0 ≤ L) : mismatch L g 0 = 0 := by
  have h := zero_sector g hL (by norm_num : (0:ℝ) ≤ 1)
  rw [product_coefficient g _ hL zero_le_one,ordered_coefficient] at h
  exact sub_eq_zero.mpr (mul_left_cancel₀ (by positivity) h)

theorem odd_match (g : Couplings n p) {L : ℝ} (hL : 0 ≤ L) {k : ℕ} (hk : Odd k) :
    mismatch L g k = 0 := by
  have h := odd_sector g L 1 hk
  rw [product_coefficient g _ hL zero_le_one,ordered_coefficient] at h
  exact sub_eq_zero.mpr (mul_left_cancel₀ (by positivity) h)

theorem difference_series (g : Couplings n p) {L Γ : ℝ} (hL : 0 ≤ L) (hΓ : 0 ≤ Γ) :
    HasSum (fun k : ℕ => Γ^k / (2:ℝ)^n * mismatch L g k)
      (productTrace L Γ g - Z L Γ g) := by
  simp only [mismatch,mul_sub]
  exact (cube_series g hL hΓ).sub (ordered_series g hL hΓ)

/-- Exact next open claim at unit activity. -/
def CubeShuffle : Prop :=
  ∀ n p : ℕ, 0 < n → 2 ≤ p → ∀ L : ℝ, 0 < L →
    ∀ (g : Couplings n p) (j : ℕ), mismatch L g (2*(j+1)) = 0
end Paper3
