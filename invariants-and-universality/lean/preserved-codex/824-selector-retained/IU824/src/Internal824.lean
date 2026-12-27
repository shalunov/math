import Candidate
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
open IU16410
namespace Brief824
universe u
variable {M : Sets.{u}}

namespace ZF

theorem fst_of_pair {x y a b : M.obj} (h : ZF M) (p : M.ordered x y = M.ordered a b) :
    x = a := by
  have f : M.mem (M.singleton x) (M.ordered a b) := by
    rw [← p]
    exact (h.pair_spec ..).mpr (.inl rfl)
  have g : M.mem a (M.singleton x) := by
    rcases (h.pair_spec ..).mp f with e | e
    · rw [e]
      exact (h.pair_spec ..).mpr (.inl rfl)
    · rw [e]
      exact (h.pair_spec ..).mpr (.inl rfl)
  exact ((h.pair_spec ..).mp g).elim Eq.symm Eq.symm

theorem ordered_inj (h : ZF M) {x y a b : M.obj} (p : M.ordered x y = M.ordered a b) :
    x = a ∧ y = b := by
  have hx := h.fst_of_pair p
  subst a
  have aux : ∀ u v, M.ordered x u = M.ordered x v → u = x ∨ u = v := by
    intro u v he
    have f : M.mem (M.pair x u) (M.ordered x v) := by
      rw [← he]
      exact (h.pair_spec ..).mpr (.inr rfl)
    have g : M.mem u (M.pair x u) := (h.pair_spec ..).mpr (.inr rfl)
    rcases (h.pair_spec ..).mp f with e | e
    · rw [e] at g
      exact Or.inl (((h.pair_spec ..).mp g).elim id id)
    · rw [e] at g
      exact (h.pair_spec ..).mp g
  refine ⟨rfl, ?_⟩
  rcases aux _ _ p with a | a
  · rcases aux _ _ p.symm with b | b
    · exact a.trans b.symm
    · exact b.symm
  · exact a

theorem ne_empty (h : ZF M) {X x : M.obj} (a : M.mem x X) : X ≠ M.empty :=
  fun e => h.empty_spec x (e ▸ a)

theorem inhabited_of_ne (h : ZF M) {X : M.obj} (a : X ≠ M.empty) : ∃ x, M.mem x X := by
  apply Classical.byContradiction
  intro H
  exact a (h.ext _ _ fun x => ⟨fun hx => False.elim (H ⟨x,hx⟩),
    fun hx => False.elim (h.empty_spec x hx)⟩)

theorem bound (h : ZF M) {g x y : M.obj} (a : M.atPair g x y) :
    M.mem y (M.sUnion (M.sUnion g)) :=
  (h.union_spec ..).mpr ⟨M.pair x y,
    (h.union_spec ..).mpr ⟨_, a, (h.pair_spec ..).mpr (.inr rfl)⟩,
    (h.pair_spec ..).mpr (.inr rfl)⟩

theorem fmap (h : ZF M) {g X Y i j : M.obj} (e : M.Map g X Y) (a : M.atPair g i j) :
    M.mem i X ∧ M.app g i = j := by
  obtain ⟨k,hk,eq⟩ := e.1 _ a
  obtain ⟨rfl,rfl⟩ := h.ordered_inj eq
  exact ⟨hk,rfl⟩
end ZF

namespace Syntax
open Formula
def neg (p : Formula) : Formula := .imp p .bot
def both (p q : Formula) : Formula := neg (.imp p (neg q))
def either (p q : Formula) : Formula := .imp (neg p) q
def equiv (p q : Formula) : Formula := both (.imp p q) (.imp q p)
def someQ (p : Formula) : Formula := neg (.all (neg p))
def pr (t a b : Nat) : Formula :=
  .all (equiv (.mem 0 (t+1)) (either (.eq 0 (a+1)) (.eq 0 (b+1))))
def ord (t a b : Nat) : Formula :=
  someQ (both (pr 0 (a+1) (a+1)) (someQ (both (pr 0 (a+2) (b+2)) (pr (t+2) 1 0))))
def cell (g a b : Nat) : Formula :=
  someQ (both (ord 0 (a+1) (b+1)) (.mem 0 (g+1)))

variable (s : Nat → M.obj) (p q : Formula)
theorem both_ok : (both p q).holds M.mem s ↔ p.holds M.mem s ∧ q.holds M.mem s := by
  change (¬ (p.holds M.mem s → ¬q.holds M.mem s)) ↔ _
  constructor
  · intro a
    exact ⟨Classical.byContradiction fun n => a fun h _ => n h,
      Classical.byContradiction fun n => a fun _ => n⟩
  · exact fun h a => a h.1 h.2
theorem either_ok : (either p q).holds M.mem s ↔ p.holds M.mem s ∨ q.holds M.mem s := by
  change (¬p.holds M.mem s → q.holds M.mem s) ↔ _
  constructor
  · intro a
    exact (Classical.em (p.holds M.mem s)).elim Or.inl (fun h => Or.inr (a h))
  · exact fun h n => h.elim (fun a => False.elim (n a)) id
theorem equiv_ok : (equiv p q).holds M.mem s ↔ (p.holds M.mem s ↔ q.holds M.mem s) :=
  (both_ok ..).trans ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.mp,h.mpr⟩⟩
theorem some_ok : (someQ p).holds M.mem s ↔ ∃ x, p.holds M.mem (push x s) := by
  change (¬∀ x, ¬p.holds M.mem (push x s)) ↔ _
  exact Classical.not_forall_not
theorem neg_ok : (neg p).holds M.mem s ↔ ¬p.holds M.mem s := Iff.rfl
theorem imp_ok : (p.imp q).holds M.mem s ↔ (p.holds M.mem s → q.holds M.mem s) := Iff.rfl
theorem all_ok : p.all.holds M.mem s ↔ ∀ x, p.holds M.mem (push x s) := Iff.rfl
theorem mem_ok (i j : Nat) : (.mem i j : Formula).holds M.mem s ↔ M.mem (s i) (s j) := Iff.rfl
theorem eq_ok (i j : Nat) : (.eq i j : Formula).holds M.mem s ↔ s i = s j := Iff.rfl

variable (h : ZF M)
include h
theorem pr_ok (t a b : Nat) : (pr t a b).holds M.mem s ↔ s t = M.pair (s a) (s b) := by
  simp only [pr, all_ok, equiv_ok, mem_ok, either_ok, eq_ok, push]
  exact ⟨fun H => h.ext _ _ fun x => (H x).trans (h.pair_spec ..).symm,
    fun E x => by rw [E]; exact h.pair_spec ..⟩
theorem ord_ok (t a b : Nat) : (ord t a b).holds M.mem s ↔ s t = M.ordered (s a) (s b) := by
  simp only [ord, some_ok, both_ok, pr_ok _ h, push]
  constructor
  · rintro ⟨u,rfl,v,rfl,e⟩
    exact e
  · exact fun e => ⟨_,rfl,_,rfl,e⟩
theorem cell_ok (g a b : Nat) : (cell g a b).holds M.mem s ↔ M.atPair (s g) (s a) (s b) := by
  simp only [cell, some_ok, both_ok, ord_ok _ h, mem_ok, push]
  constructor
  · rintro ⟨u,rfl,e⟩
    exact e
  · exact fun e => ⟨_,rfl,e⟩
end Syntax
end Brief824
