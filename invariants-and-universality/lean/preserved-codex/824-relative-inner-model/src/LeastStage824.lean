import WitnessTests824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410
namespace Brief824.Relative
open Syntax
universe u
variable {M : Sets.{u}} (h : ZF M)

abbrev RuleF := Nat → Nat → Nat → Nat → Nat → Formula

def presents (M : Sets.{u}) (p : M.obj) (P : M.obj → M.obj → Prop) (q : RuleF) :=
  ∀ (v : Nat → M.obj) (w z d i a : Nat), v w = M.omega → v z = M.empty → v d = p →
    ((q w z d i a).holds M.mem v ↔ P (v i) (v a))

def least (M : Sets.{u}) (P : M.obj → M.obj → Prop) (i a : M.obj) :=
  M.Ordinal a ∧ P i a ∧ ∀ b, M.mem b a → ¬P i b

def firstF (q : RuleF) (w z d i a : Nat) :=
  both (Rank.F.ordinal a) (both (q w z d i a)
    (.all (.imp (.mem 0 (a+1)) (neg (q (w+1) (z+1) (d+1) (i+1) 0)))))

variable {p a b S i : M.obj} {P : M.obj → M.obj → Prop} {q : RuleF}
theorem first_ok (k : presents M p P q) : presents M p (least M P) (firstF q) := by
  intro v w z d i a u e t
  have g := fun x => k (push x v) (w+1) (z+1) (d+1) (i+1) 0 u e t
  rw [firstF,both_ok,Rank.F.ordinal_ok,both_ok,k v w z d i a u e t]
  simp only [least,all_ok,imp_ok,mem_ok,neg_ok,g,push]

include h
theorem least_exists (k : presents M p P q) (o : M.Ordinal a) (e : P i a) :
    ∃ b, least M P i b := by
  let v := push M.omega (push M.empty (push p fun _ => i))
  obtain ⟨D,b⟩ := h.separation (q 1 2 3 4 0) v (M.succ a)
  have c : ∀ x, M.mem x D ↔ M.mem x (M.succ a) ∧ P i x :=
    fun x => (b _).trans (and_congr Iff.rfl (k (push x v) 1 2 3 4 0 rfl rfl rfl))
  obtain ⟨m,u,l⟩ := h.foundation D (h.ne_empty ((c a).mpr ⟨(h.succ_iff ..).mpr (.inl rfl),e⟩))
  obtain ⟨w,y⟩ := (c _).mp u
  have t := h.succ_ord o
  exact ⟨m,ZF.downward t w,y,fun x z r => l _ z ((c x).mpr ⟨t.1 _ w _ z,r⟩)⟩

theorem least_unique (e : least M P i a) (u : least M P i b) : a = b := by
  rcases h.compare e.1 u.1 with v|v|v
  · exact v
  · exact False.elim (u.2.2 _ v e.2.1)
  · exact False.elim (e.2.2 _ v u.2.1)

theorem sup_ord (e : ∀ x, M.mem x S → M.Ordinal x) : M.Ordinal (M.sUnion S) := by
  have g : ∀ x, M.mem x (M.sUnion S) → M.Ordinal x := by
    intro x t
    obtain ⟨y,u,v⟩ := (h.union_spec ..).mp t
    exact ZF.downward (e y u) v
  refine ⟨?_,fun x u => (g x u).1,fun x y u v => h.compare (g x u) (g y v)⟩
  intro x u t w
  obtain ⟨y,m,r⟩ := (h.union_spec ..).mp u
  exact (h.union_spec ..).mpr ⟨y,m,(e _ m).1 _ r _ w⟩

theorem collect_least (k : presents M p P q)
    (total : ∀ x, M.mem x S → ∃ y, M.Ordinal y ∧ P x y) :
    ∃ B, ∀ y, M.mem y B ↔ ∃ x, M.mem x S ∧ least M P x y := by
  let s := push M.omega (push M.empty fun _ => p)
  have u := fun x y => first_ok k (push y (push x s)) 2 3 4 1 0 rfl rfl rfl
  obtain ⟨B,g⟩ := h.replacement (firstF q 2 3 4 1 0) s S (by
    intro x m
    obtain ⟨y,o,v⟩ := total _ m
    obtain ⟨b,l⟩ := least_exists h k o v
    exact ⟨b,(u x b).mpr l,fun t e => least_unique h ((u x t).mp e) l⟩)
  exact ⟨B,fun y => (g _).trans (exists_congr fun x => and_congr Iff.rfl (u x y))⟩

theorem bound (k : presents M p P q)
    (total : ∀ x, M.mem x S → ∃ y, M.Ordinal y ∧ P x y) :
    ∃ b, M.Ordinal b ∧ ∀ x, M.mem x S → ∃ i, M.Ordinal i ∧ M.sub i b ∧ P x i := by
  obtain ⟨B,g⟩ := collect_least h k total
  refine ⟨_,sup_ord h (S := B) ?_,?_⟩
  · intro y t
    obtain ⟨_,_,v⟩ := (g y).mp t
    exact v.1
  · intro x m
    obtain ⟨y,o,v⟩ := total _ m
    obtain ⟨b,l⟩ := least_exists h k o v
    exact ⟨b,l.1,fun t u => (h.union_spec ..).mpr ⟨_,(g _).mpr ⟨_,m,l⟩,u⟩,l.2.1⟩
end Brief824.Relative
