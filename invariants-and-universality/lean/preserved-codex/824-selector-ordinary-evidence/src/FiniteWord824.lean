import Conjunction824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
open IU16410
namespace Brief824.Word
open Indexed Syntax
universe u
variable {M : Sets.{u}} (h : ZF M)

/-- An integer encodes a finite list of marked positions by adjoining
one position i to a previous list k at succ(pair(i,k)). Membership is
defined by the least set closed under the two introduction rules. -/
def closed (M : Sets.{u}) (j Z : M.obj) :=
  ∀ i k v, idx M i k v → (i = j ∨ M.mem k Z) → M.mem (M.succ v) Z
def marked (M : Sets.{u}) (w j : M.obj) :=
  ∀ Z, closed M j Z → M.mem w Z

include h
theorem mark0 (j : M.obj) : ¬ marked M M.empty j := by
  obtain ⟨S,s⟩ := h.separation (neg (.eq 0 1)) (fun _ => M.empty) M.omega
  intro m
  have closedS : closed M j S := by
    intro i k v u _
    apply (s _).mpr
    refine ⟨h.succ_nat u.2.2.1,?_⟩
    change M.succ v ≠ M.empty
    exact h.ne_empty ((h.succ_iff v v).mpr (.inl rfl))
  have n : M.empty ≠ M.empty := ((s _).mp (m S closedS)).2
  exact n rfl

theorem cons {i k v : M.obj} (u : idx M i k v) (j : M.obj) :
    marked M (M.succ v) j ↔ i = j ∨ marked M k j := by
  constructor
  · intro m
    by_cases ij : i = j
    · exact .inl ij
    refine .inr (fun Z hz => ?_)
    apply Classical.byContradiction
    intro nk
    obtain ⟨D,d⟩ := h.separation (neg (.eq 0 1)) (fun _ => M.succ v) Z
    have test : ∀ a, M.mem a D ↔ M.mem a Z ∧ a ≠ M.succ v := fun a => d a
    have stable : closed M j D := by
      intro a b c e choice
      have orig := choice.imp_right fun t => ((test _).mp t).1
      apply (test _).mpr
      refine ⟨hz _ _ _ e orig,?_⟩
      intro eq
      have cv := Path.succ_inj h e.2.2.1 u.2.2.1 eq
      subst c
      obtain ⟨rfl,rfl⟩ := Address.unique h e u
      exact nk (orig.resolve_left ij)
    exact ((test _).mp (m D stable)).2 rfl
  · intro m Z hz
    exact hz _ _ _ u (m.imp_right fun t => t Z hz)

def term (w j Z : Nat) : Formula :=
  .all (.all (.all (.imp (Syntax.index (w+3) 2 1 0)
    (.imp (either (.eq 2 (j+3)) (.mem 1 (Z+3)))
      (someQ (both (Path.F.inc 1 0) (.mem 0 (Z+4))))))))
theorem term_ok (s : Nat → M.obj) (w j Z : Nat) (hw : s w = M.omega) :
    (term w j Z).holds M.mem s ↔ closed M (s j) (s Z) := by
  simp only [term,all_ok,imp_ok,either_ok,eq_ok,mem_ok,some_ok,both_ok,Path.F.inc_ok h _,
    push,exists_eq_left,closed]
  exact forall_congr' fun i => forall_congr' fun k => forall_congr' fun v =>
    imp_congr (index_ok h (push v (push k (push i s))) (w+3) 2 1 0 hw) Iff.rfl

theorem marks_in : RelIn M (fun i j => marked M i.val j.val) := by
  refine rel_by h _ (.all (.imp (term 4 1 0) (.mem 2 0))) (fun _ => M.omega) ?_
  intro x y t
  rw [all_ok]
  apply forall_congr'
  intro Z
  rw [imp_ok,term_ok h _ _ _ _ rfl,mem_ok]
  rfl

theorem mark_table :
    ∃ E, ∀ i j, nat M i → nat M j → (M.atPair E i j ↔ marked M i j) := by
  obtain ⟨E,e⟩ := marks_in h
  exact ⟨E,fun _ _ ni nj => e ⟨_,ni⟩ ⟨_,nj⟩⟩

/-- All subsets of any internally finite ordinal have a marking word. -/
theorem cover (S : M.obj) : ∀ n, nat M n → ∃ v, nat M v ∧
    ∀ j, nat M j → (marked M v j ↔ M.mem j n ∧ M.mem j S) := by
  obtain ⟨E,e⟩ := mark_table h
  let P := fun n => ∃ v, nat M v ∧ ∀ j, nat M j →
    (M.atPair E v j ↔ M.mem j n ∧ M.mem j S)
  have all : ∀ n, nat M n → P n := by
    let q := someQ (both (.mem 0 2) (.all (.imp (.mem 0 3)
      (equiv (cell 4 1 0) (both (.mem 0 2) (.mem 0 5))))))
    refine h.omega_induction P q (push M.omega (push E fun _ => S)) ?_ ?_ ?_
    · intro n
      simp only [q,P,some_ok,both_ok,mem_ok,all_ok,imp_ok,equiv_ok,cell_ok _ h,push,nat]
    · refine ⟨M.empty,h.zero_nat,?_⟩
      intro j nj
      rw [e _ _ h.zero_nat nj]
      exact ⟨fun m => False.elim (mark0 h _ m),fun t => False.elim (h.empty_spec _ t.1)⟩
    intro i ni p
    obtain ⟨k,nk,b⟩ := p
    by_cases a : M.mem i S
    · obtain ⟨v,u⟩ := Address.index_total h ni nk
      refine ⟨_,h.succ_nat u.2.2.1,?_⟩
      intro j nj
      rw [e _ _ (h.succ_nat u.2.2.1) nj,cons h u,← e k j nk nj,b _ nj,h.succ_iff]
      grind
    · refine ⟨_,nk,?_⟩
      intro j nj
      rw [b _ nj,h.succ_iff]
      grind
  intro n nn
  obtain ⟨v,nv,f⟩ := all _ nn
  exact ⟨v,nv,fun j nj => (e _ _ nv nj).symm.trans (f j nj)⟩

theorem real_marks {x : M.obj} (rx : real M x) {n : M.obj} (nn : nat M n) :
    ∃ v, nat M v ∧ ∀ j, M.mem j n → (marked M v j ↔ M.app x j = M.one) := by
  obtain ⟨S,s⟩ := h.separation (cell 1 0 2) (push x fun _ => M.one) n
  obtain ⟨v,nv,b⟩ := cover h S n nn
  refine ⟨v,nv,?_⟩
  intro j jn
  have nj := h.lt_nat nn jn
  rw [b _ nj,s,cell_ok _ h]
  simp only [push,jn,true_and,h.cell_app rx nj]
end Brief824.Word
