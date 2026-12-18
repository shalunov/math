module

public import Paper3.Closure
public import Paper3.Checkpoint
@[expose] public section

noncomputable section
open MeasureTheory
namespace Paper3
variable {n p : ℕ}

theorem all_match (g : Couplings n p) (k : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    mismatch L g k = 0 := by
  unfold mismatch
  simp_rw [Labels.diagonal _ _ _ hL]
  exact sub_self _

theorem all_sectors (g : Couplings n p) (k : ℕ) {L Γ : ℝ} (hL : 0 ≤ L) (hΓ : 0 ≤ Γ) :
    productTerm L Γ g k = orderedTerm L Γ g k := by
  rw [product_coefficient _ _ hL hΓ,ordered_coefficient]
  simp_rw [Labels.diagonal _ _ _ hL]

/-- Product loop representation of the original finite matrix trace. -/
theorem feynman_kac (g : Couplings n p) {L Γ : ℝ} (hL : 0 ≤ L) (hΓ : 0 ≤ Γ) :
    Z L Γ g = ∫ ω, Real.exp (action L g ω) ∂bareN n L Γ := by
  have h := difference_series g hL hΓ
  simp only [all_match _ _ hL,mul_zero] at h
  exact (sub_eq_zero.mp (h.unique hasSum_zero)).symm

theorem product_identity : ProductIdentity :=
  fun _ _ _ _ _ _ hL hΓ g => feynman_kac g hL.le hΓ.le
theorem positive_even_interleaving : PositiveEvenInterleaving :=
  fun _ _ _ _ _ _ hL hΓ g _ => all_sectors g _ hL.le hΓ.le
theorem cube_shuffle : CubeShuffle := fun _ _ _ _ _ hL g _ => all_match g _ hL.le
theorem remaining_shuffle : RemainingShuffle := fun _ _ _ _ _ hL g _ => all_match g _ hL.le
end Paper3
