module

public import DotChar
public import ColorSeparation

/-! Hankel characters, signed tests, and displacement. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 660000
noncomputable section

namespace Spectral
open Finset AddChar
variable {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K] [DecidableEq K]
variable {n : ℕ} (ψ : AddChar F K) {x₀ : F}

lemma shift_sum (C : F → ℝ) (v : F) : (∑ a, C (a+v)) = ∑ a, C a :=
  Equiv.sum_comp (Equiv.addRight v) C

lemma no_pair (u v : F) (h : ψ (u-v) ≠ 1) : ψ u ≠ 1 ∨ ψ v ≠ 1 := by
  by_contra! hh
  exact h ((char_cancel ψ _ _).mp (hh.1.trans hh.2.symm))

lemma orbit_two (h : ψ x₀ ≠ 1) (C : F → ℝ) (nn : ∀ a, 0 ≤ C a)
    {w : F} (hw : w ≠ 0) (hc : ∀ a, ψ (a*w) ≠ 1 → C a = 3) :
    4*(Fintype.card F:ℝ) ≤ 3 * ∑ a, C a := by
  let v := x₀ / w
  have hv : v*w = x₀ := div_mul_cancel₀ _ hw
  have ha (a : F) : 3 ≤ C (a+v) + C a := by
    rcases no_pair ψ ((a+v)*w) (a*w) (by simpa [add_mul,hv] using h) with h1 | h2
    · rw [hc _ h1]
      linarith [nn a]
    · rw [hc _ h2]
      linarith [nn (a+v)]
  have hb := Finset.sum_le_sum (s:=univ) (fun i _ => ha i)
  rw [Finset.sum_add_distrib,shift_sum,sum_const,card_univ,nsmul_eq_mul] at hb
  linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card F)]

lemma orbit_three [CharP F 3] (h : ψ x₀ ≠ 1) (C : F → ℝ) (nn : ∀ a, 0 ≤ C a)
    {w : F} (hw : w ≠ 0) (hc : ∀ a, ψ (a*w) ≠ 1 → C a = 2) :
    4*(Fintype.card F:ℝ) ≤ 3 * ∑ a, C a := by
  let v := x₀ / w
  have hv : v*w = x₀ := div_mul_cancel₀ _ hw
  have hd : ψ (x₀+x₀) ≠ 1 := by
    rw [ψ.map_add_eq_mul,←sq]
    exact roots_three_sq_ne (char_exp (p:=3) ψ x₀) h
  have he (a : F) := no_pair ψ ((a+v)*w) (a*w) (by simpa [add_mul,hv] using h)
  have ha (a : F) : 4 ≤ C (a+v+v) + C (a+v) + C a := by
    have hh := no_pair ψ ((a+v+v)*w) (a*w) (by simpa [add_mul,hv,add_assoc] using hd)
    rcases he a with h1 | h1
    · rw [hc _ h1]
      rcases hh with h2 | h2
      · rw [hc _ h2]
        linarith [nn a]
      · rw [hc _ h2]
        linarith [nn (a+v+v)]
    · rw [hc _ h1]
      rcases he (a+v) with h2 | h2
      · rw [hc _ h2]
        linarith [nn (a+v)]
      · rw [hc _ h2]
        linarith [nn (a+v+v)]
  have hb := Finset.sum_le_sum (s:=univ) (fun i _ => ha i)
  simp only [Finset.sum_add_distrib,add_assoc,shift_sum,sum_const,card_univ,nsmul_eq_mul] at hb
  linarith

end Spectral
