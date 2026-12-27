import DDCriterion
import ADCellBudget

/-! With a tolerance fixed before the stage and without fixing the
phase, successful forecasts of decorated words determine actual quotients. -/
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel DualGauge Decoration
open scoped Classical

variable (T : Trees) (e : Tolerances) {n t : ℕ}

theorem thirds (h : 2 ≤ n) : 3 ≤ DualGauge.scale T e n := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [DualGauge.scale]
  apply Nat.le_floor
  have hl : 9 ≤ DualGauge.copies T e n := by
    have := many_copies T e n
    have := R_large (n+1)
    omega
  have ha : (3:ℝ) ≤ Real.sqrt (DualGauge.copies T e n) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    norm_num
    exact_mod_cast hl
  have hk : 0 < (DualGauge.actual T e n).k :=
    Nat.mul_pos Stage.blocks_pos (DualGauge.actual T e n).c.property
  have hb : (1:ℝ) ≤ (DualGauge.actual T e n).k := by exact_mod_cast hk
  have hc : (1:ℝ) ≤ (DualGauge.angleAt T e n).q := by
    exact_mod_cast (DualGauge.angleAt T e n).pos
  rw [Nat.cast_ofNat]
  exact (ha.trans (le_mul_of_one_le_right (by positivity) hb)).trans
    (le_mul_of_one_le_right (mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)) (one_le_pow₀ hc))

def unambiguous (t : ℕ) (δ : ℝ) :=
  ∀ n ≥ max 2 (born T (t+1)), ∀ h : t+1 ≤ Variable.rank T n, ∀ j k : Row T n,
    ∀ f : ℕ → Letter, fits (DualGauge.angleAt T e n).q δ (twisted T e n j) f →
      fits (DualGauge.angleAt T e n).q δ (twisted T e n k) f → π T h j = π T h k

theorem phase_separation (t : ℕ) : ∃ δ > 0, unambiguous T e t δ := by
  obtain ⟨α,hα,hh⟩ := uniform_margin T e t
  refine ⟨α/6,by positivity,?_⟩
  intro n hn h j k f hj hk
  obtain ⟨ha,hb⟩ := max_le_iff.mp hn
  obtain ⟨l,u,v,hq,hu,hv,hd⟩ := close_arc (size_twisted T e n j)
    (size_twisted T e n k) (by positivity) hj hk
  have hw := hq.trans ((Nat.mul_le_mul_right l (thirds T e ha)).trans_eq (mul_comm _ _))
  by_contra hne
  have he := hh n hb h j k hne u l v l hu hv hw hw
  linarith

end ToralAbC.Nested.Descent.Shift.Paired
