import IU823Sem
import IU884Internal

/-! Membership-language interpretation for §8.9.1. All syntax and parameter
    indices are external. All values and quantified assignments are in M.obj. -/

set_option autoImplicit false

open FirstOrder FirstOrder.Language
open InvariantsUniversality.Internal884
open IU823FO

namespace IU891.ReverseZF

universe u v

/-- This is the original model's membership on the original carrier. -/
@[instance_reducible] def structureOf (M : Model.{u}) : lang.Structure M.obj where
  funMap := fun {_} f => nomatch f
  RelMap := fun {_} R => match R with
    | Relation.mem => fun t => M.mem (t 0) (t 1)

attribute [local instance] structureOf

theorem belongs_iff (M : Model.{u}) (x y : M.obj) :
    belongs x y ↔ M.mem x y := Iff.rfl

variable {α : Type v} {n : ℕ}

/-- Membership has no function symbols, including nullary ones. -/
def symbol : lang.Term α → α
  | .var a => a
  | .func f _ => nomatch f

def freeOf (t : lang.Term (α ⊕ Fin n)) : List α :=
  match symbol t with
  | .inl a => [a]
  | .inr _ => []

/-- Traverse both arguments of each atom, ignoring bound indices. -/
def occurrences : ∀ {k}, lang.BoundedFormula α k → List α
  | _, .falsum => []
  | _, .equal t u => freeOf t ++ freeOf u
  | _, .rel Relation.mem ts => freeOf (ts 0) ++ freeOf (ts 1)
  | _, .imp p q => occurrences p ++ occurrences q
  | _, .all p => occurrences p

/-- Mathlib appends the fresh bound variable. The destination stack puts it
    first and shifts every old address up one place. -/
def under (r : α ⊕ Fin n → ℕ) : α ⊕ Fin (n+1) → ℕ :=
  Sum.elim (fun a => r (.inl a) + 1)
    (Fin.snoc (fun i : Fin n => r (.inr i) + 1) 0)

def compile : ∀ {k}, lang.BoundedFormula α k → (α ⊕ Fin k → ℕ) → IU16410.Formula
  | _, .falsum, _ => .bot
  | _, .equal t u, r => .eq (r (symbol t)) (r (symbol u))
  | _, .rel Relation.mem ts, r => .mem (r (symbol (ts 0))) (r (symbol (ts 1)))
  | _, .imp p q, r => .imp (compile p r) (compile q r)
  | _, .all p, r => .all (compile p (under r))

open IU16410 (push)

variable {M : Model.{u}}

theorem under_bound (r : α ⊕ Fin n → ℕ) (s : ℕ → M.obj) (w : Fin n → M.obj)
    (h : ∀ i, s (r (.inr i)) = w i) (x : M.obj) (i : Fin (n+1)) :
    push x s (under r (.inr i)) = Fin.snoc (α := fun _ => M.obj) w x i := by
  induction i using Fin.lastCases with
  | last => simp [under, push]
  | cast i => simp [under, push, h]

theorem read_term (t : lang.Term (α ⊕ Fin n)) (r : α ⊕ Fin n → ℕ)
    (e : α → M.obj) (w : Fin n → M.obj) (s : ℕ → M.obj)
    (hf : ∀ a ∈ freeOf t, s (r (.inl a)) = e a)
    (hb : ∀ i, s (r (.inr i)) = w i) :
    s (r (symbol t)) = t.realize (Sum.elim e w) := by
  cases t with
  | func f _ => exact nomatch f
  | var a =>
    cases a with
    | inl a => exact hf a (by simp [freeOf, symbol])
    | inr i => exact hb i

/-- Arbitrary initial bound context and arbitrary parameter environment.
    Only the free symbols occurring in the formula need assigned addresses. -/
theorem compile_iff (p : lang.BoundedFormula α n) (r : α ⊕ Fin n → ℕ)
    (e : α → M.obj) (w : Fin n → M.obj) (s : ℕ → M.obj)
    (hf : ∀ a ∈ occurrences p, s (r (.inl a)) = e a)
    (hb : ∀ i, s (r (.inr i)) = w i) :
    (compile p r).holds M.mem s ↔ p.Realize e w := by
  induction p generalizing s with
  | falsum => exact Iff.rfl
  | equal t u =>
    rw [occurrences] at hf
    rw [compile, IU16410.Formula.holds, BoundedFormula.Realize,
      read_term t r e w s (fun a ha => hf a (List.mem_append_left _ ha)) hb,
      read_term u r e w s (fun a ha => hf a (List.mem_append_right _ ha)) hb]
  | rel R ts =>
    cases R with
    | mem =>
      rw [occurrences] at hf
      rw [compile, IU16410.Formula.holds, 
        read_term (ts 0) r e w s (fun a ha => hf a (List.mem_append_left _ ha)) hb,
        read_term (ts 1) r e w s (fun a ha => hf a (List.mem_append_right _ ha)) hb]
      exact Iff.rfl
  | imp p q ihp ihq =>
    rw [occurrences] at hf
    rw [compile, IU16410.Formula.holds, BoundedFormula.Realize,
      ihp r w s (fun a ha => hf a (List.mem_append_left _ ha)) hb,
      ihq r w s (fun a ha => hf a (List.mem_append_right _ ha)) hb]
  | all p ih =>
    rw [occurrences] at hf
    rw [compile, IU16410.Formula.holds, BoundedFormula.Realize]
    exact forall_congr' fun x =>
      ih (under r) (Fin.snoc (α := fun _ => M.obj) w x) (push x s) (fun a ha => hf a ha) (under_bound r s w hb x)

end IU891.ReverseZF
