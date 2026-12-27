import Parameter824

/-! Transfer the full first-order separation and replacement schemas
through an elementary membership embedding, across arbitrary universes. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
open IU16410
namespace Brief824.Degree.Downward
open Syntax
universe u v
variable {M : Sets.{u}} {N : Sets.{v}}

theorem plain (p : Formula) (s : Nat → M.obj) :
    p.holds M.mem s ↔ Relative.interp M (fun _ => True) s p := by
  induction p generalizing s with
  | eq | mem | bot => exact Iff.rfl
  | imp _ _ a b => exact imp_congr (a _) (b _)
  | all _ ih =>
    refine forall_congr' fun x => ?_
    exact (ih (push x s)).trans ⟨fun v _ => v,fun g => g trivial⟩

theorem change_vars (p : Formula) (s t : Nat → M.obj) (r : Nat → Nat)
    (j : ∀ i, s (r i) = t i) :
    (Relative.rename p r).holds M.mem s ↔ p.holds M.mem t := by
  rw [plain,Relative.rename_ok,show (fun i => s (r i)) = t from funext j,← plain]

def sepF (p : Formula) := someQ (.all (equiv (.mem 0 1)
  (both (.mem 0 2) (Relative.rename p (push 0 fun i => i+3)))))

def totalF (p : Formula) : Formula := .all (.imp (.mem 0 1)
  (someQ (both (Relative.rename p (push 0 (push 1 fun i => i+3)))
    (.all (.imp (Relative.rename p (push 0 (push 2 fun i => i+4))) (.eq 0 1))))))

def rangeF (p : Formula) := someQ (.all (equiv (.mem 0 1)
  (someQ (both (.mem 0 3) (Relative.rename p (push 1 (push 0 fun i => i+4)))))))

theorem sepF_ok (p : Formula) (s : Nat → M.obj) (a : M.obj) :
    (sepF p).holds M.mem (push a s) ↔
      ∃ b, ∀ x, M.mem x b ↔ M.mem x a ∧ p.holds M.mem (push x s) := by
  simp only [sepF,some_ok,all_ok,equiv_ok,mem_ok,both_ok,push]
  refine exists_congr fun b => forall_congr' fun x =>
    iff_congr Iff.rfl (and_congr Iff.rfl (change_vars _ _ _ _ ?_))
  rintro (_|i) <;> rfl

theorem totalF_ok (p : Formula) (s : Nat → M.obj) (a : M.obj) :
    (totalF p).holds M.mem (push a s) ↔
      ∀ x, M.mem x a → ∃ y, p.holds M.mem (push y (push x s)) ∧
        ∀ z, p.holds M.mem (push z (push x s)) → z = y := by
  simp only [totalF,all_ok,imp_ok,mem_ok,some_ok,both_ok,eq_ok,push]
  refine forall_congr' fun x => imp_congr Iff.rfl (exists_congr fun y =>
    and_congr (change_vars _ _ _ _ ?_) (forall_congr' fun z =>
      imp_congr (change_vars _ _ _ _ ?_) Iff.rfl))
  all_goals rintro (_|_|i) <;> rfl

theorem rangeF_ok (p : Formula) (s : Nat → M.obj) (a : M.obj) :
    (rangeF p).holds M.mem (push a s) ↔
      ∃ b, ∀ y, M.mem y b ↔ ∃ x, M.mem x a ∧ p.holds M.mem (push y (push x s)) := by
  simp only [rangeF,some_ok,all_ok,equiv_ok,mem_ok,both_ok,push]
  refine exists_congr fun b => forall_congr' fun y =>
    iff_congr Iff.rfl (exists_congr fun x => and_congr Iff.rfl (change_vars _ _ _ _ ?_))
  rintro (_|_|i) <;> rfl

def Elementary (N : Sets.{v}) (M : Sets.{u}) (e : N.obj → M.obj) :=
  ∀ (p : Formula) (s : Nat → N.obj), p.holds N.mem s ↔ p.holds M.mem (e ∘ s)

theorem compose_push {X : Type u} {Y : Type v} (f : X → Y) (s : Nat → X) (a : X) :
    f ∘ push a s = push (f a) (f ∘ s) := by
  funext i
  cases i <;> rfl

variable {e : N.obj → M.obj} (j : Elementary N M e) (h : ZF M)
include j h

theorem separation (p : Formula) (s : Nat → N.obj) (a : N.obj) :
    ∃ b, ∀ x, N.mem x b ↔ N.mem x a ∧ p.holds N.mem (push x s) := by
  rw [← sepF_ok,j,compose_push,sepF_ok]
  exact h.separation _ _ _

theorem replacement (p : Formula) (s : Nat → N.obj) (a : N.obj)
    (f : ∀ x, N.mem x a → ∃ y, p.holds N.mem (push y (push x s)) ∧
      ∀ z, p.holds N.mem (push z (push x s)) → z = y) :
    ∃ b, ∀ y, N.mem y b ↔ ∃ x, N.mem x a ∧ p.holds N.mem (push y (push x s)) := by
  rw [← totalF_ok,j,compose_push,totalF_ok] at f
  rw [← rangeF_ok,j,compose_push,rangeF_ok]
  exact h.replacement _ _ _ f
end Brief824.Degree.Downward
