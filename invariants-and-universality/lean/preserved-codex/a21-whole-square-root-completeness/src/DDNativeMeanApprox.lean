import DDNativeMinor
import Mathlib.Tactic.Linarith

noncomputable section
namespace ToralAbC.Nested.Descent.Shift.Paired.Native
open Function

theorem mean_selected_approx {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → ℝ) (g : Y → ℝ) {s : X → Y} (hs : Injective s)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hg0 : ∀ y, 0 ≤ g y) (hg1 : ∀ y, g y ≤ 1)
    (h : ∀ x, f x = g (s x)) :
    |mean f - mean g| ≤ 1 - (Fintype.card X:ℝ)/Fintype.card Y := by
  let D := (Fintype.card X:ℝ)/Fintype.card Y
  have hy : (0:ℝ) < Fintype.card Y := by positivity
  have hr : D ≤ 1 := (div_le_one hy).mpr (by exact_mod_cast Fintype.card_le_of_injective _ hs)
  have hD : 0 ≤ 1-D := sub_nonneg.mpr hr
  have h₁ := mean_minor f g hg0 hs (fun x => (h x).le)
  have h₂ := mean_minor (fun x => 1-f x) (fun y => 1-g y)
    (fun y => sub_nonneg.mpr (hg1 y)) hs (fun x => by rw [h x])
  rw [mean_sub,mean_sub,mean_const,mean_const] at h₂
  have hf := mean_nonneg f hf0
  have hF : mean f ≤ 1 := by
    have H := mean_nonneg (fun x => 1-f x) (fun x => sub_nonneg.mpr (hf1 x))
    rw [mean_sub,mean_const] at H
    exact sub_nonneg.mp H
  have h₁' : D * mean f ≤ mean g := by
    unfold D
    rw [div_mul_eq_mul_div,div_le_iff₀ hy,mul_comm (mean g)]
    exact h₁
  have h₂' : D * (1-mean f) ≤ 1-mean g := by
    unfold D
    rw [div_mul_eq_mul_div,div_le_iff₀ hy,mul_comm (1-mean g)]
    exact h₂
  have h₃ := mul_le_mul_of_nonneg_right hF hD
  have h₄ := mul_le_mul_of_nonneg_right (show 1-mean f ≤ 1 by linarith) hD
  exact abs_le.mpr ⟨by linarith only [h₂',h₄],by linarith only [h₁',h₃]⟩

#print axioms mean_selected_approx
end ToralAbC.Nested.Descent.Shift.Paired.Native
