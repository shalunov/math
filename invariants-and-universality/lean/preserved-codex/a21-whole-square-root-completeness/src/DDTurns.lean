import DDCheap

/-! Count bad cells in an actual full parent period by selecting a
turn of at most the average letter cost. -/
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel DualGauge Decoration
open scoped Classical

variable (T : Trees) (e : Tolerances) {n : ℕ} {x y : Tape Letter} {a : ℤ} {C : Code Letter}

theorem turn_sum (n : ℕ) (C : Code Letter) (x y : Tape Letter) (a : ℤ) :
    cost C x y a (widthAt T e (n+1)) =
      ∑ m : Fin (widthAt T e n), ∑ c : Fin (number T e n), cellCost T e C x y a m c := by
  rw [total_shape,total,Nat.mul_assoc,cost_parts]
  apply Finset.sum_congr rfl
  intro m _
  rw [cost_parts]
  apply Finset.sum_congr rfl
  intro c _
  unfold cellCost idx
  rw [Nat.cast_mul,add_mul,mul_assoc,add_assoc]

theorem many_addresses (n : ℕ) :
    3 ≤ (DualGauge.actual T e n).F.groups.val ∧ 48 ≤ number T e n := by
  let B := DualGauge.actual T e n
  have hg : 48 ≤ B.F.groups.val := by
    change 48 ≤ (config T n).groups.val
    have := groups_large T n
    have := R_large (n+1)
    nlinarith
  refine ⟨(by decide : 3 ≤ 48).trans hg,?_⟩
  have h₁ : 0 < B.F.grid.N := B.F.grid.firstBlock.pos
  have h₂ : 0 < (phaseAt T e n).s.val := (phaseAt T e n).s.property
  apply le_trans hg
  exact (Nat.le_mul_of_pos_right _ (Nat.mul_pos h₁ (Nat.mul_pos h₂ h₂))).trans
    (Nat.le_mul_of_pos_left _ Stage.blocks_pos)

theorem cheap_turn {δ : ℝ} (he : 576*cost C x y a (widthAt T e (n+1)) ≤
    (widthAt T e (n+1):ℝ)*δ) :
    ∃ m : Fin (widthAt T e n),
      24*(∑ c : Fin (number T e n), cellCost T e C x y a m c) ≤
        number T e n * ((period T e n:ℝ)*δ/24) := by
  have hp : Nonempty (Fin (widthAt T e n)) := ⟨⟨0,(DualGauge.angleAt T e n).pos⟩⟩
  by_contra! h
  have hs := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr hp) (fun i _ => h i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,
    ← turn_sum] at hs
  have hh : (widthAt T e (n+1):ℝ) = (widthAt T e n:ℝ)*number T e n*period T e n := by
    rw [total_shape,total,Nat.cast_mul,Nat.cast_mul]
  rw [hh] at he
  linarith only [he,hs]

end ToralAbC.Nested.Descent.Shift.Paired
