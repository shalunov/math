import Push824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410
namespace Brief824.Relative
open Syntax
universe u
variable {M : Sets.{u}} (h : ZF M)

def number (M : Sets.{u}) : Nat → M.obj
  | 0 => M.empty
  | n+1 => M.succ (number M n)

def node (M : Sets.{u}) (k a b : M.obj) := M.ordered k (M.ordered a b)

/-- C lists a formula and its subterms at internal finite depths.
Each subterm may be listed at several heights. -/
def below (M : Sets.{u}) (C n c : M.obj) := ∃ i, M.mem i n ∧ M.atPair C i c
def atom (M : Sets.{u}) (k : M.obj) :=
  k = number M 0 ∨ k = number M 1 ∨ k = number M 2
def legal (M : Sets.{u}) (C n k a b : M.obj) :=
  (atom M k ∧ nat M a ∧ nat M b) ∨
  (k = number M 3 ∧ below M C n a ∧ below M C n b) ∨
  (k = number M 4 ∧ below M C n a ∧ b = a)
def syntaxTree (M : Sets.{u}) (C : M.obj) :=
  ∀ n c, M.atPair C n c → nat M n ∧
    ∃ k a b, c = node M k a b ∧ legal M C n k a b

namespace F
def numeral : Nat → Nat → Formula
  | 0, i => .all (neg (.mem 0 (i+1)))
  | n+1, i => someQ (both (numeral n 0) (Path.F.inc 0 (i+1)))
def nodeF (c k a b : Nat) := someQ (both (ord 0 (a+1) (b+1)) (ord (c+1) (k+1) 0))
def belowF (C n c : Nat) := someQ (both (.mem 0 (n+1)) (cell (C+1) 0 (c+1)))
def atomF (k : Nat) := either (numeral 0 k) (either (numeral 1 k) (numeral 2 k))
def legalF (w C n k a b : Nat) :=
  either (both (atomF k) (both (.mem a w) (.mem b w)))
    (either (both (numeral 3 k) (both (belowF C n a) (belowF C n b)))
      (both (numeral 4 k) (both (belowF C n a) (.eq b a))))
def treeF (w C : Nat) := Formula.all (.all (.imp (cell (C+2) 1 0) (both (.mem 1 (w+2))
  (someQ (someQ (someQ (both (nodeF 3 2 1 0) (legalF (w+5) (C+5) 4 2 1 0))))))))

include h
theorem numeral_ok (v : Nat → M.obj) (n i : Nat) :
    (numeral n i).holds M.mem v ↔ v i = number M n := by
  induction n generalizing v i with
  | zero =>
    simp only [numeral,all_ok,neg_ok,mem_ok,push,number]
    exact ⟨fun a => h.ext _ _ fun x => iff_of_false (a x) (h.empty_spec x),
      fun e x => e.symm ▸ h.empty_spec x⟩
  | succ n ih =>
    simp only [numeral,some_ok,both_ok,ih,Path.F.inc_ok h _,push,number]
    exact ⟨fun ⟨_,e,v⟩ => v.trans (congrArg _ e),fun v => ⟨_,rfl,v⟩⟩

theorem node_ok (v : Nat → M.obj) (c k a b : Nat) :
    (nodeF c k a b).holds M.mem v ↔ v c = node M (v k) (v a) (v b) := by
  simp only [nodeF,some_ok,both_ok,ord_ok _ h,push,node]
  exact ⟨fun ⟨_,e,v⟩ => v.trans (congrArg _ e),fun v => ⟨_,rfl,v⟩⟩

theorem below_ok (v : Nat → M.obj) (C n c : Nat) :
    (belowF C n c).holds M.mem v ↔ below M (v C) (v n) (v c) := by
  simp only [belowF,some_ok,both_ok,mem_ok,cell_ok _ h,push,below]

theorem tree_ok (v : Nat → M.obj) (w C : Nat) (e : v w = M.omega) :
    (treeF w C).holds M.mem v ↔ syntaxTree M (v C) := by
  simp only [treeF,legalF,atomF,all_ok,imp_ok,cell_ok _ h,both_ok,mem_ok,some_ok,
    node_ok h _,either_ok,numeral_ok h _,below_ok h _,eq_ok,push,e,syntaxTree,legal,atom,nat]
end F
include h
theorem number_nat (n : Nat) : nat M (number M n) := by
  induction n with
  | zero => exact h.zero_nat
  | succ n ih => exact h.succ_nat ih
theorem number_inj {i j : Nat} (q : number M i = number M j) : i = j := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j =>
      change M.empty = M.succ (number M j) at q
      exact False.elim (h.empty_spec (number M j) (q.symm ▸ (h.succ_iff ..).mpr (.inl rfl)))
  | succ i ih =>
    cases j with
    | zero =>
      change M.succ (number M i) = M.empty at q
      exact False.elim (h.empty_spec (number M i) (q ▸ (h.succ_iff ..).mpr (.inl rfl)))
    | succ j => exact congrArg Nat.succ (ih (Path.succ_inj h (number_nat h i) (number_nat h j) q))

theorem node_inj {k a b l x y : M.obj} (u : node M k a b = node M l x y) :
    k = l ∧ a = x ∧ b = y :=
  ⟨(h.ordered_inj u).1,h.ordered_inj (h.ordered_inj u).2⟩
end Brief824.Relative
