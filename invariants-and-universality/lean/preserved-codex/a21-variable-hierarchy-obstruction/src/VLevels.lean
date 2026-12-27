import VRows

/-! Actual finite quotients of the row carrier, with inter-level maps and
the two substitution tests. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Variable
open Graded Scheduled Symbolic Branch History

variable (T : Trees) (e : Tolerances) {n t u : ℕ}

theorem inc (T : Trees) (n : ℕ) : rank T n ≤ rank T (n+1) := rank_mono T (Nat.le_succ n)

abbrev roster (n : ℕ) := numerical n (rank T n)
abbrev Q (h : t ≤ rank T n) := (roster T n).Level (h.trans (Nat.le_succ _))

def π (h : t ≤ rank T n) (j : Row T n) : Q T h :=
  (roster T n).project (h.trans (Nat.le_succ _)) j

def expose (h : t ≤ rank T n) : Q T h ≃ Code n t :=
  ((roster T n).display (h.trans (Nat.le_succ _))).trans (vecCode n t)

theorem expose_row (h : t ≤ rank T n) (j : Row T n) :
    expose T h (π T h j) = trim (h.trans (Nat.le_succ _)) (code T n j) := rfl

def lower (h : t ≤ u) (k : u ≤ rank T n) : Q T k → Q T (h.trans k) :=
  (roster T n).truncate h (k.trans (Nat.le_succ _))

theorem lower_row (h : t ≤ u) (k : u ≤ rank T n) (x : Row T n) :
    lower T h k (π T k x) = π T (h.trans k) x :=
  (roster T n).truncate_project _ _ _

theorem lower_view (h : t ≤ u) (k : u ≤ rank T n) (x : Q T k) :
    expose T (h.trans k) (lower T h k x) = trim h (expose T k x) := by
  refine Quotient.inductionOn x fun y => ?_
  change expose T _ (lower T h k (π T k y)) = trim h (expose T k (π T k y))
  rw [lower_row]
  rfl

theorem refine_count (h : t ≤ u) (k : u ≤ rank T n) (q : Q T (h.trans k)) :
    Nat.card {y : Q T k // lower T h k y = q} = Scale.size n ^ (u-t) :=
  (roster T n).fiber_card h _ q

theorem adjacent (k : t+1 ≤ rank T n) (q : Q T ((Nat.le_succ t).trans k)) :
    Nat.card {y : Q T k // lower T (Nat.le_succ t) k y = q} = 2^(4*Scale.E n) :=
  (roster T n).adjacent_card _ q

theorem nclasses (h : t ≤ rank T n) : Nat.card (Q T h) = Scale.size n ^ t :=
  (roster T n).level_card _

theorem q0 (x y : Row T n) : π T (Nat.zero_le _) x = π T (Nat.zero_le _) y :=
  (roster T n).empty_level _ _

theorem product_equivalence (h : t ≤ rank T n) (j k : Row T (n+1)) :
    π T (h.trans (inc T n)) j = π T (h.trans (inc T n)) k ↔
      ∀ z, π T h (old T e n j z) = π T h (old T e n k z) := by
  have H := (frame T e n).product h (toNext T e n j) (toNext T e n k)
  rw [← (expose T (h.trans (inc T n))).injective.eq_iff,expose_row,expose_row]
  simp only [← (expose T h).injective.eq_iff,expose_row,old,old_code]
  erw [new_code T e n j,new_code T e n k] at H
  exact H.symm

theorem central_equivalence (h : rank T n+1 ≤ rank T (n+1)) (j k : Row T (n+1)) :
    π T h j = π T h k ↔
    ∀ z, (frame T e n).central z → old T e n j z = old T e n k z := by
  have H := (frame T e n).center (toNext T e n j) (toNext T e n k)
  rw [← (expose T h).injective.eq_iff,expose_row,expose_row]
  simp only [old,(fromOld T e n).injective.eq_iff]
  erw [new_code T e n j,new_code T e n k] at H
  exact H.symm

end ToralAbC.Nested.Variable
