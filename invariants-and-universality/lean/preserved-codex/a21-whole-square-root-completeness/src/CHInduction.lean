import CHTransfer

/-! All inherited levels, including pairs with nontrivial even displacement.
The old bound is only at the old stage on the actual old quotient. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Channel
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer
variable (T : Trees) (e : Tolerances)
variable {n t : ℕ} {α : ℝ}

def distinctAt (h : t ≤ Variable.rank T n) (α : ℝ) :=
  ∀ j k : Row T n, π T h j ≠ π T h k →
    Replacement.Apart (θ T e n).q (Scale.R n) α (decorated T e n j) (decorated T e n k)

theorem physical_step (ha : 0 < α) (ha' : α < 1/7) (j k : Row T (n+1))
    (i : (bank T e n).Ix)
    (hd : ∀ d f, (bank T e n).select (code T (n+1) j) d i ≠
      (bank T e n).select (code T (n+1) k) f i)
    (sep : ∀ x y : Row T n, code T n x i ≠ code T n y i →
      Replacement.Apart (θ T e n).q (Scale.R n) α (decorated T e n x) (decorated T e n y)) :
    Replacement.Apart (θ T e (n+1)).q (Scale.R (n+1))
      (α-2/(Scale.R n:ℝ)-1/(Scale.R (n+1):ℝ))
      (decorated T e (n+1) j) (decorated T e (n+1) k) := by
  have H := (bank T e n).transfer (code T (n+1) j) (code T (n+1) k) i
    (packets T e n j) (packets T e n k) (guard_R n) (Scale.R_pos (n+1))
    (guard_reps T e n) (enough_cells T e n) ha ha' hd (by
      intro x y hxy
      apply sep (sourceRow T e n j x) (sourceRow T e n k y)
      rw [source_formula,source_formula]
      exact hxy)
  rw [denom,packet_twist,packet_twist]
  exact fun o a p b hx hy hx' hy' =>
    (step_debt n ha ha').trans (H o a p b hx hy hx' hy')

theorem inherited_step (h : t ≤ Variable.rank T n) (ha : 0 < α) (ha' : α < 1/7)
    (hs : distinctAt T e h α) :
    distinctAt T e (h.trans (inc T n))
      (α-2/(Scale.R n:ℝ)-1/(Scale.R (n+1):ℝ)) := by
  intro j k hd
  rw [ne_eq,← (expose T (h.trans (inc T n))).injective.eq_iff,expose_row,expose_row] at hd
  obtain ⟨d,hne⟩ := Function.ne_iff.mp hd
  let i : (bank T e n).Ix := d.castLE (h.trans (Nat.le_succ _))
  have hi : i.val < (bank T e n).F.r := d.isLt.trans_le h
  refine physical_step T e ha ha' j k i ?_ ?_
  · intro x y
    erw [Bank.selected_inherited _ _ _ _ hi,Bank.selected_inherited _ _ _ _ hi]
    exact hne
  · intro x y hxy
    apply hs x y
    intro he
    have hh := congrArg (expose T h) he
    rw [expose_row,expose_row] at hh
    exact hxy (congrFun hh d)

end ToralAbC.Nested.Channel
