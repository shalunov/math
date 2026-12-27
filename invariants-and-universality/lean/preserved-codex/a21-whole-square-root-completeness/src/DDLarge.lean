import DDOne

/-! The geometry and error thresholds required by a fixed finite code
are eventually automatic. A single conull origin bound works for
all periods containing it. -/
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel DualGauge Decoration
open scoped Classical

variable (T : Trees) (e : Tolerances)

theorem ticks_grow (n : ℕ) : n+1 ≤ ticksAt T e n := by
  have ha (m : ℕ) : m+1 ≤ Scale.R m := by
    induction m with
    | zero => have := R_large 0; omega
    | succ m ih => have := R_triple m; omega
  have hh : n+1 ≤ copiesAt T e n := by
    unfold copiesAt
    have := DualGauge.many_copies T e n
    have := ha (n+1)
    omega
  exact hh.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by have := big n; omega)))

theorem width_grow (n : ℕ) : n+1 ≤ widthAt T e n := by
  induction n with
  | zero => exact (DualGauge.angleAt T e 0).pos
  | succ n ih =>
    rw [total_shape]
    have hh := (many_addresses T e n).2
    have hu : n+2 ≤ total T e n := by
      have he := Nat.mul_le_mul ih hh
      unfold total
      omega
    exact hu.trans (Nat.le_mul_of_pos_right _ (period_pos T e n))

theorem short_late (C : Code Letter) : ∀ᶠ n in atTop, short C (widthAt T e n) := by
  have hf : ∀ᶠ n : ℕ in atTop, ∀ j ∈ C.sites, j.natAbs ≤ n :=
    (eventually_all_finset C.sites).mpr fun j _ => eventually_ge_atTop _
  filter_upwards [hf] with n hn
  intro j hj
  have := hn j hj
  have := width_grow T e n
  omega

theorem ticks_late {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, 24 ≤ (ticksAt T e n:ℝ)*δ := by
  obtain ⟨m,hm⟩ := exists_nat_gt (24/δ)
  filter_upwards [eventually_ge_atTop m] with n hn
  exact (div_le_iff₀ hd).mp (hm.le.trans (Nat.cast_le.mpr
    (hn.trans ((Nat.le_succ n).trans (ticks_grow T e n)))))

theorem at_origin {C : Code Letter} {x y : Tape Letter} {δ : ℝ} {Q : ℕ} {a : ℤ}
    (hf : forecasts C x y (δ/1152)) (ha : a ≤ 0) (ha' : 0 < a+Q) :
    576*cost C x y a Q ≤ (Q:ℝ)*δ := by
  have he := expense_budget (q:=1) (M:=Q) (u:=a) (b:=Q) (c:=Q) (by decide)
    hf (by omega) (by simp [ha])
  rw [expense_eq,mul_one] at he
  linarith

end ToralAbC.Nested.Descent.Shift.Paired
