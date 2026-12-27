import FACell

/-! Disjoint projected spans give a single pair of endpoint corrections
per color. The 128 units saved in each nonempty cell pay for both. -/
noncomputable section
namespace ToralAbC.Symbolic.DepthOne.Fine
open Spacer Replacement Feldman Finset Rule
open scoped Classical

variable {m p q T U n d t : ℕ} {a b : Fin n} {z z' : Bool}
    {A : Type} {f g : ℕ → A}

theorem stream_bound (X : Track m (T+2)) (Y : Track m (U+2))
    (G : Replacement.Grid m p q) (ht : 0 < t) (hne : a ≠ b)
    (hf : Cells 8 t a z f d) (hg : Cells 8 t b z' g d)
    (hL : 0 < span 8 (n*d) t)
    (hx : ∀ i, X.x i < d * span 8 (n*d) t) (hy : ∀ i, Y.x i < d * span 8 (n*d) t)
    (hG : ∀ i j, G.cell i = G.cell j →
      X.bin hL i = X.bin hL j ∧ Y.bin hL i = Y.bin hL j)
    (he : ∀ i, f (X.x i) = g (Y.x i)) :
    512 * m ≤ 64 * (T + U + 2) + 3 * (Fintype.card G.Used * span 8 (n*d) t) := by
  by_cases hm : m = 0
  · subst m; exact Nat.zero_le _
  have pos : 0 < Fintype.card G.Used :=
    Fintype.card_pos_iff.mpr ⟨G.cell ⟨0,Nat.pos_of_ne_zero hm⟩⟩
  have hsum := sum_le_sum (s := univ)
    (fun c _ => cell_weight X Y G ht hne hf hg hL hx hy hG he c)
  rw [sum_add_distrib, ← mul_sum, G.mass, sum_const, smul_eq_mul,
      sum_add_distrib, ← mul_sum, sum_add_distrib, sum_const, smul_eq_mul,
      card_univ, Nat.mul_comm _ 128, ← Nat.mul_assoc _ 3, Nat.mul_comm _ 3,
      Nat.mul_assoc 3] at hsum
  have h₁ := G.span_sum X.localIndex
  have h₂ := G.span_sum Y.localIndex
  omega
end ToralAbC.Symbolic.DepthOne.Fine
