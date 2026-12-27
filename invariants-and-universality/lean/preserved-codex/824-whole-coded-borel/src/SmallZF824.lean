import SmallSchemas824
import Path824

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
open IU16410
namespace Brief824.Degree.Downward
open Syntax
universe u v
variable {M : Sets.{u}} {N : Sets.{v}} {e : N.obj → M.obj}

structure Closed (N : Sets.{v}) (M : Sets.{u}) (e : N.obj → M.obj) : Prop where
  elementary : Elementary N M e
  empty : e N.empty = M.empty
  omega : e N.omega = M.omega
  pair : ∀ a b, e (N.pair a b) = M.pair (e a) (e b)
  union : ∀ a, e (N.sUnion a) = M.sUnion (e a)
  power : ∀ a, e (N.power a) = M.power (e a)
  app : ∀ a b, e (N.app a b) = M.app (e a) (e b)

namespace Closed
variable (j : Closed N M e)
include j

theorem eq (x y : N.obj) : e x = e y ↔ x = y :=
  (j.elementary (.eq 0 1) (push x fun _ => y)).symm

theorem mem (x y : N.obj) : N.mem x y ↔ M.mem (e x) (e y) :=
  j.elementary (.mem 0 1) (push x fun _ => y)

theorem succ (x : N.obj) : e (N.succ x) = M.succ (e x) := by
  simp only [Sets.succ,Sets.singleton,j.union,j.pair]

theorem one : e N.one = M.one := by rw [Sets.one,j.succ,j.empty]; rfl

theorem two : e N.two = M.two := by rw [Sets.two,j.succ,j.one]; rfl

theorem cell (f x y : N.obj) : N.atPair f x y ↔ M.atPair (e f) (e x) (e y) := by
  rw [Sets.atPair,j.mem,Sets.atPair]
  simp only [Sets.ordered,Sets.singleton,j.pair]

/-- A universal statement over the image tests every outer object as soon as
the property is first-order with parameters in the image. -/
theorem test (p : Formula) (s : Nat → N.obj) {Q : M.obj → Prop}
    (d : ∀ z, p.holds M.mem (push z (e ∘ s)) ↔ Q z)
    (f : ∀ x, Q (e x)) : ∀ z, Q z := by
  have a : p.all.holds N.mem s := by
    rw [all_ok]
    intro x
    rw [j.elementary,compose_push,d]
    exact f _
  rw [j.elementary,all_ok] at a
  exact fun z => (d z).mp (a z)

theorem zf (h : ZF M) : ZF N where
  ext a b w := by
    apply (j.eq a b).mp
    apply h.ext
    apply j.test (Q:=fun z => M.mem z (e a) ↔ M.mem z (e b)) (equiv (.mem 0 1) (.mem 0 2)) (push a fun _ => b)
    · intro z
      rw [equiv_ok,mem_ok,mem_ok]
      rfl
    · intro x
      rw [← j.mem,← j.mem]
      exact w _
  empty_spec x := by
    rw [j.mem,j.empty]
    exact h.empty_spec _
  pair_spec a b x := by
    rw [j.mem,j.pair,h.pair_spec,j.eq,j.eq]
  union_spec a x := by
    rw [j.mem,j.union,h.union_spec]
    have g := j.elementary (someQ (both (.mem 0 1) (.mem 2 0))) (push a fun _ => x)
    simp only [some_ok,both_ok,mem_ok,Function.comp_apply,push] at g
    exact g.symm
  power_spec a x := by
    rw [j.mem,j.power,h.power_spec]
    exact (j.elementary (.all (.imp (.mem 0 1) (.mem 0 2))) (push x fun _ => a)).symm
  infinity := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · rw [j.mem,j.empty,j.omega]
      exact h.infinity.1.1
    · intro x
      rw [j.mem,j.mem,j.omega,j.succ]
      exact h.infinity.1.2 _
    · intro a u x m
      rw [j.mem,j.omega] at m
      rw [j.mem]
      refine h.infinity.2 (e a) ⟨?_,?_⟩ _ m
      · rw [← j.empty,← j.mem]
        exact u.1
      · apply j.test (Q:=fun z => M.mem z (e a) → M.mem (M.succ z) (e a)) (.imp (.mem 0 1) (someQ (both (Path.F.inc 1 0) (.mem 0 2)))) (fun _ => a)
        · intro z
          simp only [imp_ok,mem_ok,some_ok,both_ok,Path.F.inc_ok h,push,Function.comp_apply,exists_eq_left]
        · intro y
          rw [← j.succ,← j.mem,← j.mem]
          exact u.2 _
  foundation a ne := by
    have m : e a ≠ M.empty := by rw [← j.empty,Ne,j.eq]; exact ne
    have f := h.foundation (e a) m
    have g := j.elementary (someQ (both (.mem 0 1)
      (.all (.imp (.mem 0 1) (neg (.mem 0 2)))))) (fun _ => a)
    simp only [some_ok,both_ok,all_ok,imp_ok,neg_ok,mem_ok,push,Function.comp_apply] at g
    exact g.mpr f
  separation := Downward.separation j.elementary h
  replacement := Downward.replacement j.elementary h
  application f x y m u := by
    apply (j.eq _ _).mp
    rw [j.app]
    apply h.application _ _ _ ((j.cell ..).mp m)
    apply j.test (Q:=fun z => M.atPair (e f) (e x) z → z = e y) (.imp (Syntax.cell 1 2 0) (.eq 0 3)) (push f (push x fun _ => y))
    · intro z
      rw [imp_ok,cell_ok _ h,eq_ok]
      rfl
    · intro z
      rw [← j.cell,j.eq]
      exact u _
end Closed
end Brief824.Degree.Downward
