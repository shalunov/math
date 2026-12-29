import G53Group
import Mathlib.Data.ZMod.Basic
/-! Level-sign characters on the concrete action. The values on all
sections determine a permutation up to the swap at the root. -/

noncomputable section
namespace G53

namespace Parity
def turn (g : Γ) : Bool := (run g [false]).headD false

@[simp] theorem turn_one : turn 1 = false := rfl
@[simp] theorem turn_a : turn a = true := rfl
@[simp] theorem turn_b : turn b = false := rfl
@[simp] theorem turn_c : turn c = false := rfl
@[simp] theorem turn_d : turn d = false := rfl

theorem turn_run (g : Γ) (i : Bool) : run g [i] = [turn g ^^ i] := by
  refine generated (P:=fun h => ∀ j, run h [j] = [turn h ^^ j]) ?_ ?_ g i
  · intro j
    cases j <;> rfl
  intro s hs h ih j
  change run (s*h) [j] = [(run (s*h) [false]).headD false ^^ j]
  rw [run_mul,run_mul,ih,ih]
  rcases hs with rfl|rfl|rfl|rfl <;> simp only [run_a,run_b,run_c,run_d] <;>
    cases (turn h) <;> cases j <;> rfl

theorem turn_mul (g h : Γ) : turn (g*h) = (turn g ^^ turn h) := by
  change (run (g*h) [false]).headD false = _
  rw [run_mul,turn_run h,turn_run g]
  cases (turn h) <;> rfl

def L0 (g : Γ) : ZMod 2 := if turn g then 1 else 0
def lift (f : Γ → ZMod 2) (g : Γ) : ZMod 2 := f (sec g [false]) + f (sec g [true])
def L1 := lift L0
def L2 := lift L1

theorem L0_mul (g h : Γ) : L0 (g*h) = L0 g + L0 h := by
  unfold L0
  rw [turn_mul]
  cases (turn g) <;> cases (turn h) <;> decide

theorem lift_mul (f : Γ → ZMod 2) (hf : ∀ g h : Γ, f (g*h) = f g + f h)
    (g h : Γ) : lift f (g*h) = lift f g + lift f h := by
  unfold lift
  rw [sec_mul,sec_mul,hf,hf,add_add_add_comm,turn_run h,turn_run h]
  cases (turn h)
  · rfl
  · rw [add_comm (f (sec g [false])) (f (sec g [true]))]; rfl

theorem L1_mul (g h : Γ) : L1 (g*h) = L1 g + L1 h := lift_mul L0 L0_mul g h
theorem L2_mul (g h : Γ) : L2 (g*h) = L2 g + L2 h := lift_mul L1 L1_mul g h

theorem balanceLetter {s : Γ} (hs : s = a ∨ s = b ∨ s = c ∨ s = d) (i : Bool) :
    L0 (sec s [i]) = L1 (sec s [!i]) + L2 (sec s [!i]) := by
  rcases hs with rfl|rfl|rfl|rfl <;> cases i <;>
    simp [L2,L1,lift,L0]
  decide

theorem balance (g : Γ) (i : Bool) :
    L0 (sec g [i]) = L1 (sec g [!i]) + L2 (sec g [!i]) := by
  refine generated (P:=fun h => L0 (sec h [i]) = L1 (sec h [!i]) + L2 (sec h [!i]))
    ?_ ?_ g
  · simp [L2,L1,lift,L0]
  intro s hs h ih
  have e : run h [!i] = [!(turn h ^^ i)] := by
    rw [turn_run]
    cases (turn h) <;> cases i <;> rfl
  rw [sec_mul,sec_mul,e,turn_run h,L0_mul,L1_mul,L2_mul,ih,balanceLetter hs,
      add_add_add_comm]

theorem turn_eq {g h : Γ} (e : L0 g = L0 h) : turn g = turn h := by
  unfold L0 at e
  generalize turn g = x at *
  generalize turn h = y at *
  cases x <;> cases y <;> simp_all

end Parity
open Parity

def Q (g : Γ) : ZMod 2 × ZMod 2 := (L1 g,L2 g)

theorem Q_mul (g h : Γ) : Q (g*h) = Q g + Q h := Prod.ext (L1_mul _ _) (L2_mul _ _)

@[simp] theorem Q_one : Q 1 = 0 := by simp [Q,L2,L1,lift,L0]
@[simp] theorem Q_a : Q a = 0 := by simp [Q,L2,L1,lift,L0]
@[simp] theorem Q_b : Q b = (1,1) := by simp [Q,L2,L1,lift,L0]
@[simp] theorem Q_c : Q c = (1,0) := by simp [Q,L2,L1,lift,L0]
@[simp] theorem Q_d : Q d = (0,1) := by simp [Q,L2,L1,lift,L0]

theorem Q_a_all (v : List Bool) : Q (sec a v) = 0 := by
  cases v with
  | nil => simp
  | cons i v => rw [← List.singleton_append,sec_append,sec_a,sec_one,Q_one]

theorem Q_off {s : Γ} (hs : s = b ∨ s = c ∨ s = d)
    (v : List Bool) (ne : v ≠ List.replicate v.length true) : Q (sec s v) = 0 := by
  induction v generalizing s with
  | nil => exact (ne rfl).elim
  | cons i v ih =>
    rw [← List.singleton_append,sec_append]
    cases i
    · rcases hs with rfl|rfl|rfl <;> simp [Q_a_all]
    · apply ih
      · rcases hs with rfl|rfl|rfl <;> simp
      · exact fun e => ne (congrArg (List.cons true) e)

theorem Parity.determine {g h : Γ} (same : turn g = turn h)
    (e : ∀ v, Q (sec g v) = Q (sec h v)) : g = h := by
  apply run_faithful
  intro v
  induction v generalizing g h with
  | nil => simp
  | cons i v ih =>
    have t : turn (sec g [i]) = turn (sec h [i]) := by
      apply turn_eq
      rw [balance,balance]
      exact congrArg (fun p : ZMod 2 × ZMod 2 => p.1 + p.2) (e [!i])
    have u : ∀ w, Q (sec (sec g [i]) w) = Q (sec (sec h [i]) w) := by
      intro w
      rw [← sec_append,← sec_append,e]
    rw [← List.singleton_append,run_append,run_append h,turn_run,turn_run h,same,ih t u]

theorem Q_detect (g h : Γ) (e : ∀ v, Q (sec g v) = Q (sec h v)) :
    g = h ∨ g = a*h := by
  by_cases t : turn g = turn h
  · exact Or.inl (determine t e)
  right
  apply determine
  · rw [turn_mul,turn_a]
    generalize turn g = x at *
    generalize turn h = y at *
    cases x <;> cases y <;> simp_all
  · intro v
    rw [sec_mul,Q_mul,Q_a_all,zero_add,e]

end G53
