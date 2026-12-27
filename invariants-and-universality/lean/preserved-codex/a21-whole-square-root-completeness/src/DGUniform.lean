import DGTotal

/-! A fixed positive margin at each quotient, with explicit error
reserve for future moves. Both guards are obtained by the same induction. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.DualGauge
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel
open TraceGauge
variable (T : Trees) (e : Tolerances) {n t o a p b : ℕ}

theorem one_more (h : t+1 ≤ Variable.rank T (n+1))
    (ih : ∀ ht : t+1 ≤ Variable.rank T n, prefixAt T e ht (reserve (marginAt T t) n))
    (j k : Row T (n+1)) (ne : π T h j ≠ π T h k)
    (ho : o+a ≤ (twisted T e (n+1) j).length) (hp : p+b ≤ (twisted T e (n+1) k).length)
    (ha : wide T e n a) (hb : wide T e n b) :
    reserve (marginAt T t) (n+1) < fbar (crop (twisted T e (n+1) j) o a)
      (crop (twisted T e (n+1) k) p b) := by
  have hw : t+1 ≤ Variable.rank T n+1 := by have := rank_step T n; omega
  have hd : changed T e n j k (t+1) hw := by
    rw [ne_eq,← (expose T h).injective.eq_iff,expose_row,expose_row] at ne
    exact ne
  by_cases ht : t+1 ≤ Variable.rank T n
  · have hγ : marginAt T t ≤ 1/16 := by
      unfold marginAt; linarith [beta_small (born T (t+1)-1)]
    have hα : 0 < reserve (marginAt T t) n := by
      unfold reserve; linarith [(R_recip n).1,margin_pos T t]
    have hα' : reserve (marginAt T t) n < 1/7 := by unfold reserve; linarith [(R_recip n).2]
    have he := pass T e j k hw hd hα hα'
      (from_prefix T e ht (ih ht)) ho hp ha hb
    rw [ite_eq_left ht] at he
    exact ((reserve_step n).trans (step_debt n hα hα')).trans_lt he
  · have he := pass T e j k hw hd (beta_pos n) (by linarith [beta_small n])
      (fun i _ => from_all T e (all_twisted T e n) i) ho hp ha hb
    rw [ite_eq_right ht] at he
    rw [at_birth T h ht]
    exact (birth_margin n).trans_lt he

theorem persistent (t n : ℕ) (h : t+1 ≤ Variable.rank T n) :
    prefixAt T e h (reserve (marginAt T t) n) := by
  induction n with
  | zero => exact False.elim (Nat.not_succ_le_zero _ h)
  | succ n ih =>
    intro j k ne o a p b ho hp ha hb
    exact (one_more T e h ih j k ne ho hp (enough T e ha) (enough T e hb)).le

def scale : ℕ → ℕ
  | 0 => 1
  | 1 => Scale.R 1
  | n+2 => ⌊Real.sqrt (copies T e n) * (actual T e n).k * ((angleAt T e n).q:ℝ)^2⌋₊

theorem threshold (n : ℕ) : scale T e (n+2) ≤ (angleAt T e (n+1)).q := by
  have hl : (1:ℝ) ≤ copies T e n := by
    exact_mod_cast (by decide : 1 ≤ 2).trans (at_least_two T e n)
  have hs : Real.sqrt (copies T e n) ≤ (copies T e n:ℝ) := by
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith,by nlinarith⟩
  rw [scale,next_q]
  apply Nat.floor_le_of_le
  have hh := mul_le_mul_of_nonneg_right hs
    (show 0 ≤ ((actual T e n).k:ℝ)*((angleAt T e n).q:ℝ)^2 by positivity)
  push_cast at hh ⊢
  linarith only [hh]

theorem wide_twisted (h : (angleAt T e (n+1)).q ≤ a*scale T e (n+1)) : wide T e n a := by
  cases n with
  | zero => exact enough T e h
  | succ n =>
    have hJ : 40 ≤ (actual T e (n+1)).F.grid.J :=
      (Nat.le_mul_of_pos_right _ (Scale.R_pos _)).trans (many_groups T e (n+1))
    apply (actual T e (n+1)).turn_width (copies T e (n+1)) hJ
    apply Nat.le_of_mul_le_mul_right _ (angleAt T e (n+1)).pos
    rw [← next_q]
    exact h.trans (Nat.mul_le_mul_left _ (threshold T e n))

theorem uniform_margin (t : ℕ) :
    ∃ α : ℝ, 0 < α ∧ ∀ n ≥ born T (t+1), ∀ h : t+1 ≤ Variable.rank T n,
      ∀ j k : Row T n, π T h j ≠ π T h k →
      ∀ o a p b : ℕ, o+a ≤ (angleAt T e n).q → p+b ≤ (angleAt T e n).q →
      (angleAt T e n).q ≤ a*scale T e n → (angleAt T e n).q ≤ b*scale T e n →
      α < fbar (crop (twisted T e n j) o a) (crop (twisted T e n k) p b) := by
  refine ⟨marginAt T t,margin_pos T t,?_⟩
  intro n _ h j k hn o a p b ho hp ha hb
  cases n with
  | zero => exact False.elim (Nat.not_succ_le_zero _ h)
  | succ n =>
    have he := one_more T e h (persistent T e t n) j k hn
      (ho.trans_eq (size_twisted T e _ j).symm) (hp.trans_eq (size_twisted T e _ k).symm)
      (wide_twisted T e ha) (wide_twisted T e hb)
    exact lt_trans (by unfold reserve; linarith [(R_recip (n+1)).1]) he

end ToralAbC.Nested.DualGauge
