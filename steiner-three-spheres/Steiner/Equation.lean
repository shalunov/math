module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Module

@[expose] public section

open scoped RealInnerProductSpace
open Set
noncomputable section
namespace Steiner

/-! A metric contact expressed in homothety coordinates. -/

def Q (A B c x y : ℝ) : ℝ :=
  (A^2 - 1) * x^2 + (B^2 - 1) * y^2 - 2 * (c + 1) * x * y + 4*x + 4*y - 4

def test (A : ℝ) := 2 / (A + 1)

def gap (A B c : ℝ) := (A+1)*(B+1) - 2*(c+1)

def UnitOpen (x : ℝ) := 0 < x ∧ x < 1

lemma Q_swap (A B c x y : ℝ) : Q A B c x y = Q B A c y x := by unfold Q; ring

lemma gap_sym (A B c : ℝ) : gap A B c = gap B A c := by unfold gap; ring

lemma test_open {A : ℝ} (h : 1 < A) : UnitOpen (test A) := by
  have hp : 0 < A + 1 := by linarith
  unfold UnitOpen test
  constructor
  · exact div_pos (by norm_num) hp
  · apply (div_lt_iff₀ hp).2; linarith

lemma Q_test {A B : ℝ} (ha : 1 < A) (hb : 1 < B) (c : ℝ) :
    Q A B c (test A) (test B) = 4 * gap A B c / ((A+1)*(B+1)) := by
  have hp : 0 < A+1 := by linarith
  have hp' : 0 < B+1 := by linarith
  unfold Q test gap
  field_simp
  ring

lemma test_zero {A : ℝ} (ha : 1 < A) (B c : ℝ) :
    Q A B c (test A) 0 = 0 := by
  have hp : 0 < A+1 := by linarith
  unfold Q test
  field_simp
  ring

lemma gap_pos {A B c : ℝ} (ha : 1 < A) (hb : 1 < B) (hc : c < 1) :
    0 < gap A B c := by
  unfold gap
  nlinarith

lemma mono_Q {A c x y z : ℝ} (ha : 1 < A) (B : ℝ) (hc : c < 1)
    (hz : 0 ≤ z) (hz' : z ≤ 1) (hx : 0 ≤ x) (hxy : x < y) :
    Q A B c x z < Q A B c y z := by
  have ha' : 0 < A^2 - 1 := by nlinarith
  have hd : 0 < 4 - 2*(c+1)*z := by
    rcases hz.eq_or_lt with e|e
    · rw [← e]; norm_num
    nlinarith [mul_pos (sub_pos.mpr hc) e]
  have hp : 0 < ((A^2-1)*(x+y) + (4 - 2*(c+1)*z)) * (y-x) :=
    mul_pos (add_pos_of_nonneg_of_pos (mul_nonneg ha'.le (by linarith)) hd) (by linarith)
  unfold Q
  linarith

lemma axis_neg {A y : ℝ} (ha : 1 < A) (B c : ℝ) (hy : 0 ≤ y) (h : y < test A) :
    Q A B c y 0 < 0 := by
  have hh := mono_Q ha B (show (0:ℝ) < 1 by norm_num) (le_refl 0) (by norm_num) hy h
  rw [test_zero ha] at hh
  simpa [Q] using hh

lemma axis_npos {A y : ℝ} (ha : 1 < A) (B c : ℝ) (hy : 0 ≤ y) (h : y ≤ test A) :
    Q A B c y 0 ≤ 0 := by
  rcases h.eq_or_lt with rfl|h
  · exact (test_zero ha B c).le
  exact (axis_neg ha B c hy h).le

lemma axis_neg_iff {A y : ℝ} (ha : 1 < A) (B c : ℝ) (hy : 0 ≤ y) :
    Q A B c y 0 < 0 ↔ y < test A := by
  refine ⟨fun h => ?_, axis_neg ha B c hy⟩
  by_contra! he
  rcases he.eq_or_lt with he | he
  · rw [← he, test_zero ha] at h; exact lt_irrefl _ h
  have hh := mono_Q ha B (show (0:ℝ) < 1 by norm_num) (le_refl 0) (by norm_num)
    (test_open ha).1.le he
  rw [test_zero ha] at hh
  have heq : Q A B c y 0 = Q A B 0 y 0 := by simp [Q]
  linarith

lemma q_inside {A B c x X z : ℝ} (ha : 1 < A) (hx : 0 < x) (h : x < X)
    (h0 : Q A B c 0 z ≤ 0) (h1 : Q A B c X z ≤ 0) : Q A B c x z < 0 := by
  have hX : 0 < X := hx.trans h
  by_contra! hh0
  have hs := mul_nonneg hX.le hh0
  have hp := mul_pos (mul_pos (mul_pos (show 0 < A^2-1 by nlinarith) hx) hX)
    (sub_pos.mpr h)
  have hh := mul_nonpos_of_nonneg_of_nonpos hx.le h1
  have ht := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.le) h0
  unfold Q at *
  linarith only [hp, hh, ht, hs]

theorem rectangle {A B c x X y Y : ℝ} (ha : 1 < A) (hb : 1 < B)
    (hx : 0 < x) (h : x < X) (hX : X ≤ test A)
    (hy : 0 < y) (g : y < Y) (hY : Y ≤ test B) (h1 : Q A B c X Y ≤ 0) :
    Q A B c x y < 0 := by
  have hlo : Q A B c 0 y ≤ 0 := by
    rw [Q_swap]
    exact axis_npos hb A c hy.le (g.le.trans hY)
  apply q_inside ha hx h hlo
  rw [Q_swap]
  rw [Q_swap] at h1
  apply (q_inside hb hy g _ h1).le
  rw [Q_swap]
  exact axis_npos ha B c (hx.trans h).le hX

end Steiner
