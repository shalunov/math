import DDNativeStatistics
import Mathlib.Tactic.Positivity

namespace ToralAbC.Nested.Descent.Shift.Paired.Native
open Function
open scoped Classical

theorem mean_minor {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → ℝ) (g : Y → ℝ) (hg : ∀ y, 0 ≤ g y) {s : X → Y} (hs : Injective s)
    (h : ∀ x, f x ≤ g (s x)) :
    (Fintype.card X:ℝ)*mean f ≤ (Fintype.card Y:ℝ)*mean g := by
  have hx : (Fintype.card X:ℝ) ≠ 0 := by positivity
  have hy : (Fintype.card Y:ℝ) ≠ 0 := by positivity
  simp only [mean,← mul_assoc,mul_inv_cancel₀ hx,mul_inv_cancel₀ hy,one_mul]
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun x _ => h x)).trans
  rw [← Finset.sum_image (f:=g) hs.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun y _ _ => hg y)

theorem mean_nonneg {X : Type} [Fintype X] (f : X → ℝ) (h : ∀ x, 0 ≤ f x) :
    0 ≤ mean f := by
  unfold mean
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun x _ => h x))

theorem mean_double_minoration {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X × X → ℝ) (g : Y × Y → ℝ) (hg : ∀ y, 0 ≤ g y) {s : X → Y} (hs : Injective s)
    (h : ∀ x, f x ≤ g (s x.1, s x.2))
    (hcard : Fintype.card Y ≤ 8 * Fintype.card X) :
    mean f ≤ 64 * mean g := by
  have hi : Injective (fun x : X × X => (s x.1, s x.2)) := by
    intro p q hpq
    exact Prod.ext (hs (congrArg Prod.fst hpq)) (hs (congrArg Prod.snd hpq))
  have hm := mean_minor f g hg hi h
  rw [Fintype.card_prod,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul] at hm
  have ht : (Fintype.card Y:ℝ) ≤ 8 * (Fintype.card X:ℝ) := by exact_mod_cast hcard
  have hy : (0:ℝ) ≤ Fintype.card Y := by positivity
  have hx : (0:ℝ) < Fintype.card X := by positivity
  have hb := mul_le_mul ht ht hy (by positivity : 0 ≤ 8*(Fintype.card X:ℝ))
  have hc := (hm.trans (mul_le_mul_of_nonneg_right hb (mean_nonneg g hg)))
  apply le_of_mul_le_mul_left _ (mul_pos hx hx)
  convert hc using 1; ring

#print axioms mean_double_minoration
end ToralAbC.Nested.Descent.Shift.Paired.Native
