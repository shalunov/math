import GRScale

/-! The two actual row numberings. Every coordinate uses the plan's
fixed multiplication equivalence on the corresponding pair. -/
noncomputable section
open Equiv Function
namespace ToralAbC.Nested.Graded

open Plan
variable (P : Plan)

def twoDigits : P.oldType ≃ Digits P.A 2 :=
  (prodCongr finProdFinEquiv (Equiv.refl _)).trans (finTwoArrowEquiv _).symm

def triple (b : ℕ) : (Fin b × Fin b × Fin b) ≃ Digits b 3 where
  toFun z := ![z.1,z.2.1,z.2.2]
  invFun x := (x 0,x 1,x 2)
  left_inv _ := rfl
  right_inv x := by funext i; fin_cases i <;> rfl

def threeDigits : P.newType ≃ Digits P.B 3 :=
  (prodCongr finProdFinEquiv (prodCongr finProdFinEquiv finProdFinEquiv)).trans
    (triple P.B)

abbrev FirstRow := Fin (base.val * P.d₀.val)
def firstDecode : FirstRow P ≃ P.oldType := (finCongr P.d₀_eq).trans P.oldCode.symm

def firstRoster : Roster (FirstRow P) P.A 2 :=
  ⟨P.Apos,(firstDecode P).trans (twoDigits P)⟩

theorem first_inverse (x : Digits P.A 2) :
    (firstRoster P).code.symm x = P.firstRow ((twoDigits P).symm x) := rfl

theorem first_pair (x : P.oldType) :
    (firstRoster P).code (P.firstRow x) = ![finProdFinEquiv x.1,x.2] :=
  congrArg (twoDigits P) ((firstDecode P).apply_symm_apply x)

theorem first_class (x y : FirstRow P) :
    (firstRoster P).project (by decide : 1 ≤ 2) x =
      (firstRoster P).project (by decide : 1 ≤ 2) y ↔
      (firstDecode P x).1 = (firstDecode P y).1 := by
  rw [Roster.project_eq]
  constructor
  · intro h
    exact finProdFinEquiv.injective (congrFun h 0)
  · intro h
    funext i
    fin_cases i
    exact congrArg finProdFinEquiv h

variable (s : Pos) (hs : s.val = P.oldRows)
abbrev NextRow := Fin (s.val * P.d₁.val)

def nextRoster : Roster (NextRow P s) P.B 3 :=
  ⟨P.Bpos,(P.nextEquiv s hs).trans (threeDigits P)⟩

theorem next_inverse (x : Digits P.B 3) :
    (nextRoster P s hs).code.symm x = (P.nextEquiv s hs).symm ((threeDigits P).symm x) := rfl

theorem next_triple (z : P.newType) :
    (nextRoster P s hs).code ((P.nextEquiv s hs).symm z) =
      ![finProdFinEquiv z.1,finProdFinEquiv z.2.1,finProdFinEquiv z.2.2] :=
  congrArg (threeDigits P) ((P.nextEquiv s hs).apply_symm_apply z)

theorem next_class (x y : NextRow P s) :
    (nextRoster P s hs).project (by decide : 1 ≤ 3) x =
      (nextRoster P s hs).project (by decide : 1 ≤ 3) y ↔
      (P.nextEquiv s hs x).1 = (P.nextEquiv s hs y).1 := by
  rw [Roster.project_eq]
  constructor
  · intro h
    exact finProdFinEquiv.injective (congrFun h 0)
  · intro h
    funext i
    fin_cases i
    exact congrArg finProdFinEquiv h

theorem next_q (a : Angle) (x y : NextRow P s) :
    (nextRoster P s hs).project (by decide : 2 ≤ 3) x =
      (nextRoster P s hs).project (by decide : 2 ≤ 3) y ↔
      (P.S a).q (P.nextEquiv s hs x) = (P.S a).q (P.nextEquiv s hs y) := by
  rw [Roster.project_eq]
  constructor
  · intro h
    exact Prod.ext (finProdFinEquiv.injective (congrFun h 0))
      (finProdFinEquiv.injective (congrFun h 1))
  · intro h
    funext i
    fin_cases i
    · have h₁ := congrArg Prod.fst h
      exact congrArg finProdFinEquiv h₁
    · have h₂ := congrArg Prod.snd h
      exact congrArg finProdFinEquiv h₂

theorem two_rosters :
    (firstRoster P).Counts ∧ (nextRoster P s hs).Counts :=
  ⟨(firstRoster P).counts,(nextRoster P s hs).counts⟩

end ToralAbC.Nested.Graded
