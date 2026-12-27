import NTNNestedFamily

/-! Digits on a given carrier and the actual quotients of that carrier. -/
noncomputable section
open Equiv Function
namespace ToralAbC.Nested.Graded

abbrev Digits (b d : ℕ) := Fin d → Fin b

structure Roster (X : Type) (b d : ℕ) where
  positive : 0 < b
  code : X ≃ Digits b d

variable {X : Type} {b d t u v : ℕ}

def takeDigits (h : t ≤ u) (x : Digits b u) : Digits b t :=
  fun i => x (i.castLE h)

theorem take_twice (h : t ≤ u) (k : u ≤ v) (x : Digits b v) :
    takeDigits h (takeDigits k x) = takeDigits (h.trans k) x := rfl

def pad (hb : 0 < b) (d : ℕ) (x : Digits b t) : Digits b d :=
  fun i => if hi : i.val < t then x ⟨i.val,hi⟩ else ⟨0,hb⟩

theorem pad_take (hb : 0 < b) (h : t ≤ d) (x : Digits b t) :
    takeDigits h (pad hb d x) = x := by
  funext i
  exact dite_eq_left i.isLt

namespace Roster
variable (R : Roster X b d)

def classify (h : t ≤ d) (x : X) : Digits b t := takeDigits h (R.code x)

def extend (x : Digits b t) : X := R.code.symm (pad R.positive d x)

theorem classify_extend (h : t ≤ d) (x : Digits b t) :
    R.classify h (R.extend x) = x := by
  rw [classify,extend,apply_symm_apply,pad_take]

theorem classify_onto (h : t ≤ d) : Surjective (R.classify h) :=
  fun x => ⟨R.extend x, R.classify_extend h x⟩

def relation (h : t ≤ d) : Setoid X := Setoid.ker (R.classify h)

abbrev Level (h : t ≤ d) := Quotient (R.relation h)

def project (h : t ≤ d) (x : X) : R.Level h := Quotient.mk _ x

theorem project_eq (h : t ≤ d) (x y : X) :
    R.project h x = R.project h y ↔ R.classify h x = R.classify h y :=
  by
    unfold project
    constructor
    · exact Quotient.exact
    · intro he
      apply Quotient.sound
      exact he

def display (h : t ≤ d) : R.Level h ≃ Digits b t where
  toFun := Quotient.lift (R.classify h) (fun _ _ he => he)
  invFun y := R.project h (R.extend y)
  left_inv := by
    intro q
    refine Quotient.inductionOn q fun x => ?_
    exact (R.project_eq h _ _).mpr (R.classify_extend h (R.classify h x))
  right_inv := R.classify_extend h

theorem display_project (h : t ≤ d) (x : X) :
    R.display h (R.project h x) = R.classify h x := rfl

theorem level_card (h : t ≤ d) : Nat.card (R.Level h) = b^t := by
  rw [Nat.card_congr (R.display h),Nat.card_eq_fintype_card]
  simp [Digits]

theorem empty_level (q r : R.Level (Nat.zero_le d)) : q = r :=
  (R.display _).injective (funext fun i => Fin.elim0 i)

theorem top_eq (x y : X) : R.project le_rfl x = R.project le_rfl y ↔ x = y :=
  (R.project_eq _ x y).trans R.code.injective.eq_iff

def terminal : R.Level (le_refl d) ≃ X := (R.display le_rfl).trans R.code.symm

theorem terminal_project (x : X) : R.terminal (R.project le_rfl x) = x :=
  R.code.symm_apply_apply x

def truncate (h : t ≤ u) (k : u ≤ d) (q : R.Level k) : R.Level (h.trans k) :=
  (R.display (h.trans k)).symm (takeDigits h (R.display k q))

theorem truncate_display (h : t ≤ u) (k : u ≤ d) (q : R.Level k) :
    R.display (h.trans k) (R.truncate h k q) = takeDigits h (R.display k q) :=
  apply_symm_apply _ _

theorem truncate_project (h : t ≤ u) (k : u ≤ d) (x : X) :
    R.truncate h k (R.project k x) = R.project (h.trans k) x := by
  apply (R.display _).injective
  rw [truncate_display]
  rfl

theorem truncate_id (h : t ≤ d) (q : R.Level h) : R.truncate le_rfl h q = q := by
  apply (R.display _).injective
  rw [truncate_display]
  rfl

theorem truncate_comp (h : t ≤ u) (k : u ≤ v) (l : v ≤ d) (q : R.Level l) :
    R.truncate h (k.trans l) (R.truncate k l q) = R.truncate (h.trans k) l q := by
  apply (R.display _).injective
  rw [truncate_display,truncate_display,truncate_display,take_twice]

theorem truncate_onto (h : t ≤ u) (k : u ≤ d) : Surjective (R.truncate h k) := by
  intro q
  exact Quotient.inductionOn q fun x => ⟨R.project k x,R.truncate_project h k x⟩

end Roster

end ToralAbC.Nested.Graded
