import DAColor

/-! Discard only the positions of the newly inserted markers. There is
one such position per physical block of length ell. -/
noncomputable section
namespace ToralAbC.Symbolic.DepthOne
open Spacer Replacement Feldman Finset
open scoped Classical

variable {k s D K T U L ℓ : ℕ} {a b : Fin K}

namespace Track
variable (X : Track k T) (Y : Track k U)

def fresh (ℓ : ℕ) := univ.filter (fun i => X.x i % ℓ = 0)

theorem fresh_cap (hl : 0 < ℓ) : (X.fresh ℓ).card ≤ T / ℓ + 2 := by
  have h : (X.fresh ℓ).card ≤ (univ : Finset (Fin (T / ℓ + 2))).card := by
    apply card_le_card_of_injOn (X.bin hl) (fun i _ => mem_univ _)
    intro i hi j hj he
    have eq : X.x i / ℓ = X.x j / ℓ := by rw [← X.unbin hl, ← X.unbin hl j, he]
    have h₁ := Nat.div_add_mod (X.x i) ℓ
    have h₂ := Nat.div_add_mod (X.x j) ℓ
    rw [(mem_filter.mp hi).2, eq] at h₁
    rw [(mem_filter.mp hj).2] at h₂
    exact X.inc.injective (h₁.symm.trans h₂)
  simpa using h

def keep (ℓ : ℕ) := (X.fresh ℓ ∪ Y.fresh ℓ)ᶜ

theorem keep_iff (ℓ : ℕ) (i) :
    i ∈ X.keep Y ℓ ↔ X.x i % ℓ ≠ 0 ∧ Y.x i % ℓ ≠ 0 := by
  simp [keep, fresh]

theorem fresh_loss (hl : 0 < ℓ) :
    k ≤ (X.keep Y ℓ).card + (T/ℓ + U/ℓ + 4) := by
  have hx := X.fresh_cap hl
  have hy := Y.fresh_cap hl
  have hu := card_union_le (X.fresh ℓ) (Y.fresh ℓ)
  rw [keep, card_compl, Fintype.card_fin]
  omega

theorem combined (hs : 8 ≤ s) (hne : a ≠ b) (z : Bool)
    (hB : 0 < span s (K*D) 1) (hL : 0 < L) (hl : 0 < ℓ)
    (hx : ∀ i, X.x i < D * span s (K*D) 1 * L)
    (hy : ∀ i, Y.x i < D * span s (K*D) 1 * L)
    (he : ∀ i, X.x i % ℓ ≠ 0 → Y.x i % ℓ ≠ 0 →
      signRead s D L a z (X.x i) = signRead s D L b z (Y.x i)) :
    s * k ≤ 2 * (T+U) + (8 + 3 * span s (K*D) 1) * L + s * (T/ℓ + U/ℓ + 4) := by
  have h := colored_rate X Y hs hne z hB hL hx hy (X.keep Y ℓ)
    (fun i hi => (X.keep_iff Y ℓ i).mp hi |>.elim (he i))
  exact (Nat.mul_le_mul_left s (X.fresh_loss Y hl)).trans
    (by rw [Nat.mul_add]; exact Nat.add_le_add_right h _)

end Track
end ToralAbC.Symbolic.DepthOne
