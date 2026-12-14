module
public import Steiner.Equation
public import Steiner.Metric
public import Mathlib.Tactic.LinearCombination

@[expose] public section

open scoped RealInnerProductSpace
open Set
noncomputable section
namespace Steiner

/-! A corner used twice. The larger radius is s; at the other corner y = 1 minus the radius. -/

def D (A c y : ℝ) := A^2+1-(c+1)*y
def C0 (A B c y : ℝ) := A^2 + y^2 * B^2 - 2*y*c - (1-y)^2
def K (A B c y : ℝ) := A^2*C0 A B c y - D A c y ^ 2
def p (A : ℝ) := (A-1)/(A+1)
def cut (A c : ℝ) := (A+1)/(c+1)
def slope (A B c y z : ℝ) :=
  (A^2*(B^2-1)-(c+1)^2)*(y+z)+2*A^2*(1-c)+2*(A^2+1)*(c+1)

lemma Q_expand (A B c s y : ℝ) :
    Q A B c (1-s) y = (A^2-1)*s^2 - 2*D A c y*s + C0 A B c y := by
  unfold Q D C0
  ring

lemma K_factor (A B c y z : ℝ) :
    K A B c y - K A B c z = (y-z)*slope A B c y z := by
  unfold K D C0 slope; ring

lemma K_end (A B c : ℝ) : K A B c 0 = -(3*A^2 + 1) ∧ K A B c 1 = A^2*B^2 - c^2 := by
  unfold K D C0
  constructor <;> ring

variable {A B c y z s : ℝ}

lemma slope_pos (hg : 0 < A^2*B^2-c^2) (hz : UnitOpen z) (hk : K A B c z = 0)
    (hy : UnitOpen y) : 0 < slope A B c y z := by
  have h0 := K_factor A B c 0 z
  have h1 := K_factor A B c 1 z
  rw [hk, (K_end A B c).1] at h0
  rw [hk, (K_end A B c).2] at h1
  have hL : 0 < slope A B c 0 z := by
    by_contra! hn
    have hh := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hz.1.le) hn
    linarith [sq_nonneg A]
  have hR : 0 < slope A B c 1 z := by
    by_contra! hn
    have hh := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hz.2.le) hn
    linarith
  have hi : slope A B c y z = (1-y)*slope A B c 0 z + y*slope A B c 1 z := by
    unfold slope; ring
  rw [hi]
  exact add_pos (mul_pos (sub_pos.mpr hy.2) hL) (mul_pos hy.1 hR)

lemma K_strict (hg : 0 < A^2*B^2-c^2) (hz : UnitOpen z) (hk : K A B c z = 0)
    (hy : UnitOpen y) : K A B c y < 0 ↔ y < z := by
  have hs := slope_pos hg hz hk hy
  have he := K_factor A B c y z
  rw [hk, sub_zero] at he
  rw [he]
  constructor
  · intro hn
    by_contra! h
    exact (not_lt_of_ge (mul_nonneg (sub_nonneg.mpr h) hs.le)) hn
  exact fun h => mul_neg_of_neg_of_pos (sub_neg.mpr h) hs

lemma K_unique (hg : 0 < A^2*B^2-c^2) (hz : UnitOpen z) (hk : K A B c z = 0)
    (hy : UnitOpen y) (hh : K A B c y = 0) : y = z := by
  have he := (K_factor A B c y z).symm
  rw [hh, hk, sub_zero] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (slope_pos hg hz hk hy).ne')

lemma K_root (hg : 0 < A^2*B^2-c^2) :
    ∃ z, UnitOpen z ∧ K A B c z = 0 := by
  have h0 : K A B c 0 < 0 := by rw [(K_end A B c).1]; nlinarith [sq_nonneg A]
  have h1 : 0 < K A B c 1 := ((K_end A B c).2.symm ▸ hg)
  have hc : Continuous (K A B c) := by unfold K C0 D; fun_prop
  obtain ⟨z, ⟨hz, hz'⟩, hk⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num)
    hc.continuousOn (show (0:ℝ) ∈ Icc (K A B c 0) (K A B c 1) from ⟨h0.le, h1.le⟩)
  exact ⟨z, ⟨hz.lt_of_ne (by intro e; rw [← e] at hk; exact h0.ne hk),
    hz'.lt_of_ne (by intro e; rw [e] at hk; exact h1.ne' hk)⟩, hk⟩

lemma D_positive (_ha : 1 < A) (hg : 0 < A^2*B^2-c^2)
    (hC : ∀ t : ℝ, t < 1 → 0 < C0 A B c t) (hy : UnitOpen y) (hk : K A B c y = 0) :
    0 < D A c y := by
  by_contra! hn
  have h0 : 0 < D A c 0 := by unfold D; nlinarith
  have hc : Continuous (D A c) := by unfold D; fun_prop
  obtain ⟨t, ⟨ht, ht'⟩, hz⟩ := intermediate_value_Icc' hy.1.le hc.continuousOn
    (show (0:ℝ) ∈ Icc (D A c y) (D A c 0) from ⟨hn, h0.le⟩)
  have htl := ht.lt_of_ne (by intro e; rw [← e] at hz; exact h0.ne' hz)
  have htr := ht'.trans_lt hy.2
  have hpos : 0 < K A B c t := by
    unfold K
    rw [hz, zero_pow (by decide), sub_zero]
    exact mul_pos (by nlinarith) (hC t htr)
  rcases ht'.eq_or_lt with h|h
  · rw [h, hk] at hpos; exact lt_irrefl _ hpos
  exact (K_strict hg hy hk ⟨htl,htr⟩ |>.mpr h).not_ge hpos.le

end Steiner
