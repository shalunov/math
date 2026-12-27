import GRPath

/-! The chosen plan uses exactly the numerical radices. Identify its two
row sets with the positional rosters by the actual digit encodings. -/
noncomputable section
open Equiv Function
namespace ToralAbC.Nested.Graded

open Plan

variable {X : Type} {b c d r t u : ℕ}

def digitCast (h : b = c) (d : ℕ) : Digits b d ≃ Digits c d where
  toFun x i := finCongr h (x i)
  invFun x i := (finCongr h).symm (x i)
  left_inv _ := funext fun _ => symm_apply_apply _ _
  right_inv _ := funext fun _ => apply_symm_apply _ _

namespace Roster
variable (R : Roster X b (r+1)) (n : ℕ) (h : b = Scale.size n)

def index : X ≃ Fin (Scale.rows n r) :=
  R.code.trans ((digitCast h _).trans (numerical n r).code.symm)

theorem index_classify (k : t ≤ r+1) (x : X) :
    (numerical n r).classify k (R.index n h x) =
      digitCast h t (R.classify k x) := by
  unfold index classify
  rw [trans_apply,trans_apply,apply_symm_apply]
  rfl

def indexLevel (k : t ≤ r+1) : R.Level k ≃ (numerical n r).Level k :=
  (R.display k).trans ((digitCast h t).trans ((numerical n r).display k).symm)

theorem index_project (k : t ≤ r+1) (x : X) :
    R.indexLevel n h k (R.project k x) =
      (numerical n r).project k (R.index n h x) := by
  apply ((numerical n r).display k).injective
  rw [indexLevel,trans_apply,trans_apply,apply_symm_apply,
    display_project,display_project,index_classify]

theorem index_truncate (j : t ≤ u) (k : u ≤ r+1) (q : R.Level k) :
    R.indexLevel n h (j.trans k) (R.truncate j k q) =
      (numerical n r).truncate j k (R.indexLevel n h k q) := by
  refine Quotient.inductionOn q fun x => ?_
  change R.indexLevel n h _ (R.truncate j k (R.project k x)) =
    (numerical n r).truncate j k (R.indexLevel n h k (R.project k x))
  rw [truncate_project,index_project,index_project,truncate_project]

end Roster

variable (B : Book Bits) (e : Tolerances)

def chosenFirst : RowOf (W₀ chosen B e) ≃ Fin (Scale.rows 1 1) :=
  (stageZero chosen B e).index 1 chosen_sizes.1

def chosenNext : RowOf (W₁ chosen B e) ≃ Fin (Scale.rows 2 2) :=
  (stageOne chosen B e).index 2 chosen_sizes.2

theorem chosen_first_digits (k : t ≤ 2) (x : RowOf (W₀ chosen B e)) :
    (numerical 1 1).classify k (chosenFirst B e x) =
      digitCast (show chosen.A = Scale.size 1 from chosen_sizes.1) t
        ((stageZero chosen B e).classify k x) :=
  (stageZero chosen B e).index_classify 1 chosen_sizes.1 k x

theorem chosen_next_digits (k : t ≤ 3) (x : RowOf (W₁ chosen B e)) :
    (numerical 2 2).classify k (chosenNext B e x) =
      digitCast (show chosen.B = Scale.size 2 from chosen_sizes.2) t
        ((stageOne chosen B e).classify k x) :=
  (stageOne chosen B e).index_classify 2 chosen_sizes.2 k x

theorem chosen_fibers :
    (∀ t (k : t+1 ≤ 2) q,
      Nat.card ((stageZero chosen B e).Fiber (Nat.le_succ t) k q) = 2^(4*Scale.E 1)) ∧
    (∀ t (k : t+1 ≤ 3) q,
      Nat.card ((stageOne chosen B e).Fiber (Nat.le_succ t) k q) = 2^(4*Scale.E 2)) :=
  ⟨fun _ k q => ((stageZero chosen B e).adjacent_card k q).trans chosen_sizes.1,
   fun _ k q => ((stageOne chosen B e).adjacent_card k q).trans chosen_sizes.2⟩

end ToralAbC.Nested.Graded
