import NTNEntries

/-! A two-step constructor on Books. Any legal continuation is left intact
from the third substitution onward. Neither a family nor a limit bound
is required of that continuation. -/
noncomputable section
open Equiv Function Filter Topology MeasureTheory
open scoped ContDiff
namespace ToralAbC.Nested.Plan
open Symbolic History Window

variable (P : Plan) (tailBook : Book Bits)

def zeroStep (a : Angle) (s : Pos) (l : List (Pos × Pos × Pos)) : Words Bits 0 a s := by
  classical
  exact if h : a = start ∧ s = base then
    h.1.symm ▸ h.2.symm ▸ P.entry₀
  else tailBook.words 0 a s l

theorem zeroStep_exact (l : List (Pos × Pos × Pos)) :
    P.zeroStep tailBook start base l = P.entry₀ := by
  unfold zeroStep
  rw [dite_eq_left (show start = start ∧ base = base from ⟨rfl,rfl⟩)]

def book : Book Bits where
  initial := start
  rows := base
  words
    | 0 => P.zeroStep tailBook
    | 1 => fun a s l => if hs : s.val = P.oldRows then P.entry₁ a s hs l else tailBook.words 1 a s l
    | n+2 => tailBook.words (n+2)

variable (e : Tolerances)
abbrev frame (n : ℕ) := ((P.book tailBook).path e).phase e n

theorem first_entry : (P.book tailBook).entry e 0 = P.entry₀ :=
  P.zeroStep_exact tailBook []

theorem first_height : (P.frame tailBook e 1).s.val = P.oldRows := by
  change base.val * ((P.book tailBook).entry e 0).ratio.val = P.oldRows
  rw [first_entry]
  exact P.d₀_eq

theorem second_entry : (P.book tailBook).entry e 1 =
    P.entry₁ (P.frame tailBook e 1).a (P.frame tailBook e 1).s (P.first_height tailBook e)
      (P.frame tailBook e 1).past := by
  let U := P.frame tailBook e 1
  change (if hs : U.s.val = P.oldRows then P.entry₁ U.a U.s hs U.past
    else tailBook.words 1 U.a U.s U.past) = _
  rw [dite_eq_left (P.first_height tailBook e)]

theorem second_height : (P.frame tailBook e 2).s.val = P.newRows := by
  change (P.frame tailBook e 1).s.val * ((P.book tailBook).entry e 1).ratio.val = P.newRows
  rw [second_entry]
  exact P.step_eq _ (P.first_height tailBook e)

theorem late_bounds :
    let R := (P.book tailBook).path e
    4*P.R₂^2+2 ≤ (R.ell e 0).val ∧
    max (4*P.R₃^2) (9*(R.ell e 0).val^2)+2 ≤ (R.ell e 1).val := by
  let R := (P.book tailBook).path e
  have h₀ : ((P.book tailBook).entry e 0).lower ≤ (R.ell e 0).val :=
    (R.parameters e 0).1
  have h₁ : ((P.book tailBook).entry e 1).lower ≤ (R.ell e 1).val :=
    (R.parameters e 1).1
  rw [first_entry] at h₀
  rw [second_entry] at h₁
  exact ⟨h₀,h₁⟩

theorem realized :
    let B := P.book tailBook
    let R := B.path e
    let F := fun T => family B e (control T)
    Continuous F ∧
    (∀ n w, let D := B.entry e n
      D.instruction.Implements e w ((R.step e n).h w) ∧
      ∀ z, rowLabel (s := (B.program.phase e n).s.val) (d := D.ratio.val)
        (D.instruction.perm w z) = D.letters w z) ∧
    (∀ T, ContDiff ℝ ∞ (F T).up ∧ ContDiff ℝ ∞ (F T).rev ∧
      LeftInverse (F T).rev (F T).up ∧ LeftInverse (F T).up (F T).rev ∧
      MeasurePreserving (F T).torus area area ∧ MeasurePreserving (F T).torus.symm area area) ∧
    (∀ T n, Both (e.K n) (tail e.d n) (R.T e (bits (control T)) n) (F T)) := by
  obtain ⟨hc,hk,_,_,_,hd,ht,_⟩ := smooth_tree_family (P.book tailBook) e
  exact ⟨hc.comp control_continuous,hk,fun T => (ht (control T)).2.2,
    fun T n => (hd (control T) n).2.2⟩

end ToralAbC.Nested.Plan
