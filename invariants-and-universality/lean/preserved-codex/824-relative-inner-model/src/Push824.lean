import Assignments824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410
namespace Brief824.Relative
open Syntax
universe u
variable {M : Sets.{u}} (h : ZF M)

variable {s X x t : M.obj}
include h
theorem push_env (a : env M X s) (m : M.mem x X) : ∃ t, cons M X s x t := by
  obtain ⟨n,nn,f⟩ := a
  let q := either (both (.eq 2 3) (.eq 0 4))
    (someQ (both (.mem 0 6) (both (Path.F.inc 0 3) (cell 7 0 1))))
  let P := fun i y => (i = M.empty ∧ y = x) ∨
    ∃ j, M.mem j n ∧ i = M.succ j ∧ M.atPair s j y
  have dis : ∀ j, M.empty ≠ M.succ j := by
    intro j e
    exact h.empty_spec j (e.symm ▸ (h.succ_iff j j).mpr (.inl rfl))
  have tot : ∀ i, M.mem i (M.succ n) → ∃ y, M.mem y X ∧ P i y ∧ ∀ z, P i z → z = y := by
    intro i u
    rcases cases_nat h (h.lt_nat (h.succ_nat nn) u) with rfl|⟨j,nj,rfl⟩
    · refine ⟨x,m,.inl ⟨rfl,rfl⟩,?_⟩
      rintro y (⟨_,rfl⟩|⟨k,_,v,_⟩)
      · rfl
      · exact False.elim (dis k v)
    · have jn := (h.step_le nn nj).mp u
      refine ⟨_,(f.2 _ jn).1,.inr ⟨j,jn,rfl,(f.2 _ jn).2⟩,?_⟩
      rintro y (⟨e,_⟩|⟨l,g,e,v⟩)
      · exact False.elim (dis _ e.symm)
      · obtain rfl := Path.succ_inj h nj (h.lt_nat nn g) e
        exact (h.fmap f v).2.symm
  obtain ⟨t,gt,e⟩ := h.tabulate P q (push M.empty (push x (push n fun _ => s))) (by
    intro i _ y z
    simp only [q,P,either_ok,both_ok,eq_ok,some_ok,mem_ok,Path.F.inc_ok h _,cell_ok _ h,push]) tot
  refine ⟨t,⟨_,h.succ_nat nn,gt⟩,?_,?_⟩
  · have z := h.zero_le nn
    rcases e _ z with ⟨_,b⟩|⟨k,_,b,_⟩
    · exact (h.cell_app gt z _).mpr b
    · exact False.elim (dis k b)
  · intro i ni y
    constructor
    · intro u
      obtain ⟨v,rfl⟩ := h.fmap gt u
      rcases e _ v with ⟨b,_⟩|⟨k,nk,b,w⟩
      · exact False.elim (dis _ b.symm)
      · obtain rfl := Path.succ_inj h ni (h.lt_nat nn nk) b
        exact w
    · intro u
      have v := (h.step_le nn ni).mpr (h.fmap f u).1
      apply (h.cell_app gt v _).mpr
      rcases e _ v with ⟨b,_⟩|⟨k,nk,b,w⟩
      · exact False.elim (dis _ b.symm)
      · obtain rfl := Path.succ_inj h ni (h.lt_nat nn nk) b
        exact (h.fmap f w).2.symm.trans (h.fmap f u).2

theorem cons_unique {r : M.obj} (a : cons M X s x t) (b : cons M X s x r) : t = r := by
  obtain ⟨⟨_,n,f⟩,u,m⟩ := a
  obtain ⟨⟨_,k,g⟩,v,p⟩ := b
  have e : ∀ i, nat M i → ∀ y, M.atPair t i y ↔ M.atPair r i y := by
    intro i ni y
    rcases cases_nat h ni with rfl|⟨j,nj,rfl⟩
    · rw [h.cell_app f (h.fmap f u).1,h.cell_app g (h.fmap g v).1,(h.fmap f u).2,(h.fmap g v).2]
    · exact (m _ nj y).trans (p _ nj y).symm
  refine h.ext _ _ fun d => ⟨?_,?_⟩
  · intro z
    obtain ⟨i,q,rfl⟩ := f.1 _ z
    exact (e _ (h.lt_nat n q) _).mp z
  · intro z
    obtain ⟨i,q,rfl⟩ := g.1 _ z
    exact (e _ (h.lt_nat k q) _).mpr z
end Brief824.Relative
