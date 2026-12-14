module
public import Steiner.Equation

@[expose] public section

open scoped RealInnerProductSpace
open Set
noncomputable section
namespace Steiner

/-! Exactly one tangency at three distinct prescribed corners iff all three
test gaps are positive. Here and throughout, x = 1 minus the radius. -/

def arm (A C e z : ℝ) :=
  let a := A^2-1
  let r := 2-(e+1)*z
  let d := Q A C e 0 z
  (Real.sqrt (r^2-a*d) - r) / a

theorem arm_cont (A C e : ℝ) : Continuous (arm A C e) := by
  unfold arm Q
  fun_prop

theorem arm_info {A C e z : ℝ} (ha : 1 < A) (hc : 1 < C) (_he : e < 1)
    (hz : 0 ≤ z) (hz' : z ≤ test C) :
    0 ≤ arm A C e z ∧ Q A C e (arm A C e z) z = 0 := by
  let a := A^2-1
  let r := 2-(e+1)*z
  let d := Q A C e 0 z
  have ha' : 0 < a := by unfold a; nlinarith
  have hd : d ≤ 0 := by unfold d; rw [Q_swap]; exact axis_npos hc A e hz hz'
  have hq := mul_nonpos_of_nonneg_of_nonpos ha'.le hd
  have h0 : 0 ≤ r^2-a*d := by linarith [sq_nonneg r]
  let w := Real.sqrt (r^2-a*d)
  have hw : w^2 = r^2-a*d := Real.sq_sqrt h0
  have hp : 0 ≤ w := Real.sqrt_nonneg _
  have hk : 0 ≤ w-r := by nlinarith
  constructor
  · exact div_nonneg hk ha'.le
  · change Q A C e ((w-r)/a) z = 0
    have hform (x : ℝ) : Q A C e x z = a*x^2 + 2*r*x+d := by
      unfold a r d Q; ring
    rw [hform]
    field_simp
    linarith only [hw]

theorem arm_unique {A C e z x : ℝ} (ha : 1 < A) (hc : 1 < C) (he : e < 1)
    (hz : 0 ≤ z) (hz' : z ≤ test C) (hx : 0 ≤ x) (hq : Q A C e x z = 0) :
    x = arm A C e z := by
  obtain ⟨h0, heq⟩ := arm_info ha hc he hz hz'
  have h1 := hz'.trans (test_open hc).2.le
  rcases lt_trichotomy x (arm A C e z) with h | h | h
  · have hh := mono_Q ha C he hz h1 hx h; linarith
  · exact h
  · have hh := mono_Q ha C he hz h1 h0 h; linarith

theorem arm_ends {A C e : ℝ} (ha : 1 < A) (hc : 1 < C) (he : e < 1) :
    arm A C e 0 = test A ∧ arm A C e (test C) = 0 := by
  have h := (test_open hc).1.le
  constructor
  · exact (arm_unique ha hc he (le_refl 0) h (test_open ha).1.le (test_zero ha C e)).symm
  · exact (arm_unique ha hc he h (le_refl _) (le_refl _)
      ((Q_swap A C e _ _).trans (test_zero hc A e))).symm

theorem Q_small {A C e z x : ℝ} (ha : 1 < A) (hc : 1 < C) (he : e < 1)
    (_hx : 0 ≤ x) (hz : 0 < z) (hz' : z ≤ 1) (hq : Q A C e x z = 0) :
    x < test A := by
  have hl := mono_Q (y := x) ha C he hz.le hz' (test_open ha).1.le
  by_contra! hh
  have hpos := mono_Q hc A he (test_open ha).1.le (test_open ha).2.le
    (le_refl 0) hz
  rw [Q_swap C A e 0, Q_swap C A e z, test_zero ha] at hpos
  rcases hh.eq_or_lt with h | h
  · rw [h] at hpos; linarith
  · have := hl h; linarith

theorem arm_lt {A C e z w : ℝ} (ha : 1 < A) (hc : 1 < C) (he : e < 1)
    (hz : 0 ≤ z) (h : z < w) (hw : w ≤ test C) : arm A C e w < arm A C e z := by
  obtain ⟨hw0, hweq⟩ := arm_info ha hc he (hz.trans h.le) hw
  obtain ⟨hz0, hzeq⟩ := arm_info ha hc he hz (h.le.trans hw)
  have hn := hw.trans (test_open hc).2.le
  have h1 := (Q_small ha hc he hw0 (hz.trans_lt h) hn hweq).le.trans (test_open ha).2.le
  have hlt := mono_Q hc A he hw0 h1 hz h
  rw [Q_swap C A e z, Q_swap C A e w, hweq] at hlt
  by_contra! h0
  rcases h0.eq_or_lt with h0 | h0
  · rw [← h0, hzeq] at hlt; exact lt_irrefl _ hlt
  · have := mono_Q ha C he hz (h.le.trans hn) hz0 h0; linarith

theorem arm_open {A C e z : ℝ} (ha : 1 < A) (hc : 1 < C) (he : e < 1)
    (hz : 0 < z) (hz' : z < test C) : 0 < arm A C e z ∧ arm A C e z < test A := by
  have h1 := arm_lt ha hc he hz.le hz' (le_refl _)
  have h2 := arm_lt ha hc he (le_refl 0) hz hz'.le
  rw [(arm_ends ha hc he).2] at h1
  rw [(arm_ends ha hc he).1] at h2
  exact ⟨h1, h2⟩

end Steiner
