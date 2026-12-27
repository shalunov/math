import GRPrefix

/-! Every bounded truncation fiber is indexed by its omitted coordinates. -/
noncomputable section
open Equiv Function
namespace ToralAbC.Nested.Graded

variable {X : Type} {b d t u : ℕ}

def suffix (t : ℕ) (x : Digits b u) : Digits b (u-t) :=
  fun i => x ⟨t + i.val,by omega⟩

def splice (h : t ≤ u) (x : Digits b t) (y : Digits b (u-t)) : Digits b u :=
  fun i => if hi : i.val < t then x ⟨i.val,hi⟩ else y ⟨i.val-t,by omega⟩

theorem splice_take (h : t ≤ u) (x : Digits b t) (y : Digits b (u-t)) :
    takeDigits h (splice h x y) = x := by
  funext i
  exact dite_eq_left i.isLt

theorem splice_suffix (h : t ≤ u) (x : Digits b t) (y : Digits b (u-t)) :
    suffix t (splice h x y) = y := by
  funext i
  unfold suffix splice
  rw [dite_eq_right (show ¬ t+i.val < t by omega)]
  exact congrArg y (Fin.ext (Nat.add_sub_cancel_left _ _))

theorem splice_recover (h : t ≤ u) (x : Digits b u) :
    splice h (takeDigits h x) (suffix t x) = x := by
  funext i
  unfold splice
  split
  · rfl
  · unfold suffix
    apply congrArg x
    apply Fin.ext
    dsimp
    omega

namespace Roster
variable (R : Roster X b d)

abbrev Fiber (h : t ≤ u) (k : u ≤ d) (q : R.Level (h.trans k)) :=
  {y : R.Level k // R.truncate h k y = q}

def appendClass (h : t ≤ u) (k : u ≤ d) (q : R.Level (h.trans k))
    (z : Digits b (u-t)) : R.Fiber h k q :=
  ⟨(R.display k).symm (splice h (R.display _ q) z),by
    apply (R.display _).injective
    rw [truncate_display, apply_symm_apply, splice_take]⟩

theorem append_display (h : t ≤ u) (k : u ≤ d) (q : R.Level (h.trans k))
    (z : Digits b (u-t)) :
    R.display k (R.appendClass h k q z).val = splice h (R.display _ q) z :=
  apply_symm_apply _ _

def fiberEquiv (h : t ≤ u) (k : u ≤ d) (q : R.Level (h.trans k)) :
    R.Fiber h k q ≃ Digits b (u-t) where
  toFun y := suffix t (R.display k y.val)
  invFun := R.appendClass h k q
  left_inv y := by
    apply Subtype.ext
    apply (R.display k).injective
    have e := R.truncate_display h k y.val
    rw [y.property] at e
    rw [append_display,e,splice_recover]
  right_inv z := by
    dsimp only
    rw [append_display,splice_suffix]

theorem fiber_card (h : t ≤ u) (k : u ≤ d) (q : R.Level (h.trans k)) :
    Nat.card (R.Fiber h k q) = b^(u-t) := by
  rw [Nat.card_congr (R.fiberEquiv h k q),Nat.card_eq_fintype_card]
  simp [Digits]

def oneDigit (b t : ℕ) : Digits b (t+1-t) ≃ Fin b where
  toFun z := z ⟨0,by omega⟩
  invFun a := fun _ => a
  left_inv z := by
    funext i
    exact congrArg z (Fin.ext (by dsimp; omega))
  right_inv _ := rfl

def adjacent (k : t+1 ≤ d) (q : R.Level ((Nat.le_succ t).trans k)) :
    R.Fiber (Nat.le_succ t) k q ≃ Fin b :=
  (R.fiberEquiv (Nat.le_succ t) k q).trans (oneDigit b t)

theorem adjacent_last (k : t+1 ≤ d) (q : R.Level ((Nat.le_succ t).trans k))
    (y : R.Fiber (Nat.le_succ t) k q) :
    R.adjacent k q y = R.display k y.val (Fin.last t) := rfl

theorem adjacent_append (k : t+1 ≤ d) (q : R.Level ((Nat.le_succ t).trans k))
    (a : Fin b) :
    R.display k ((R.adjacent k q).symm a).val =
      splice (Nat.le_succ t) (R.display _ q) (fun _ => a) :=
  R.append_display _ _ _ _

theorem adjacent_card (k : t+1 ≤ d) (q : R.Level ((Nat.le_succ t).trans k)) :
    Nat.card (R.Fiber (Nat.le_succ t) k q) = b := by
  rw [Nat.card_congr (R.adjacent k q),Nat.card_fin]

end Roster

end ToralAbC.Nested.Graded
