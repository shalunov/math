module

public import Paper3.Target
public import Paper3.Latest
@[expose] public section

noncomputable section
open Finset
namespace Paper3
variable {n p : ℕ}

/-- Exact unproved interleaving goal after the sectors already established. -/
def RemainingShuffle : Prop :=
  ∀ n p : ℕ, 0 < n → 2 ≤ p → ∀ L : ℝ, 0 < L →
    ∀ (g : Couplings n p) (j : ℕ), mismatch L g (2*(j+2)) = 0

theorem unresolved_series (g : Couplings n p) {L Γ : ℝ} (hL : 0 ≤ L) (hΓ : 0 ≤ Γ) :
    HasSum (fun j : ℕ => Γ^(2*(j+2)) / (2:ℝ)^n * mismatch L g (2*(j+2)))
      (productTrace L Γ g - Z L Γ g) := by
  let f := fun k : ℕ => Γ^k / (2:ℝ)^n * mismatch L g k
  have h : HasSum f (productTrace L Γ g - Z L Γ g) := difference_series g hL hΓ
  have he : Summable (fun k : ℕ => f (2*k)) :=
    h.summable.comp_injective (i:=fun k => 2*k) (by intro i j hij; dsimp at hij; omega)
  have ho : HasSum (fun k : ℕ => f (2*k+1)) 0 := by
    have hz (k : ℕ) : f (2*k+1) = 0 := by
      unfold f
      rw [odd_match g hL (show Odd (2*k+1) from ⟨k,rfl⟩),mul_zero]
    simp_rw [hz]
    exact hasSum_zero
  have hu := (he.hasSum.even_add_odd (f:=f) ho).unique h
  rw [add_zero] at hu
  apply (hasSum_nat_add_iff (f:=fun k => f (2*k)) 2).mpr
  have hsum : ∑ i ∈ range 2, f (2*i) = 0 := by
    simp [sum_range_succ,f,zero_match g hL,two_match g hL]
  rw [hsum,add_zero,← hu]
  exact he.hasSum

theorem zero_field_product_trace (g : Couplings n p) {L : ℝ} (hL : 0 ≤ L) :
    productTrace L 0 g = Z L 0 g := by
  have h := unresolved_series g hL (le_refl (0:ℝ))
  have hz (j : ℕ) : (0:ℝ)^(2*(j+2)) = 0 := zero_pow (by omega)
  simp only [hz,zero_div,zero_mul] at h
  exact sub_eq_zero.mp (h.unique hasSum_zero)
end Paper3
