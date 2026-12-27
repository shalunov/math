import SearchLift824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410
namespace Brief824.Game
open Indexed UnionCode Approx Syntax
universe u v
variable {M : Sets.{u}} {N : Sets.{v}} (h : ZF M)

def owner (M : Sets.{u}) (E : M.obj) (side : Bool) (i : O M) :=
  Holds M E i ↔ side = true

/-- The side is in slot zero, the reply to history k of length n in a
disjoint slot. Both belong to the same real. -/
noncomputable def slot (n k : O M) := pair h (one h) (pair h n k)
def follows (W E s x : M.obj) (side : Bool) :=
  ∀ n, owner M E side n → ∀ k : O M, hist M W x n.val k.val →
    (onBit M s (slot h n k) ↔ onBit M x n)
def row (i w : O M) := ∃ v, w = pair h i v
def bit (W : M.obj) (a : Bool) (w i : O M) :=
  ∃ n v, w = pair h n v ∧ (M.mem i.val n.val ∨ i = n) ∧ (Arc M W v i ↔ a = true)
def answer (W E : M.obj) (side a : Bool) (w i : O M) :=
  ∃ n v, w = pair h n v ∧ owner M E side n ∧ (Arc M W v n ↔ a = true) ∧
    ∃ k, leader M W n.val k.val v.val ∧ i = slot h n k
def constant (side a : Bool) (j : O M) :=
  (j = port h (zero h) (two h) (zero h) ∧ (!side) = a) ∨
  (j = port h (one h) (two h) (zero h) ∧ side = a) ∨
  (j = port h (two h) (two h) (zero h) ∧ true = a)

def pins (W E : M.obj) (side a : Bool) (w j : O M) :=
  constant h side a j ∨
  (∃ i, j = port h (zero h) (zero h) i ∧ bit h W a w i) ∨
  (∃ i, j = port h (one h) (two h) i ∧ answer h W E side a w i)

theorem bit_pair (W : M.obj) (a : Bool) (n v i : O M) :
    bit h W a (pair h n v) i ↔
      (M.mem i.val n.val ∨ i = n) ∧ (Arc M W v i ↔ a = true) := by
  constructor
  · rintro ⟨n',v',t,b⟩
    obtain ⟨rfl,rfl⟩ := (pair_eq h).mp t
    exact b
  · exact fun t => ⟨n,v,rfl,t⟩

theorem ans_pair (W E : M.obj) (side a : Bool) (n v i : O M) :
    answer h W E side a (pair h n v) i ↔ owner M E side n ∧ (Arc M W v n ↔ a = true) ∧
      ∃ k, leader M W n.val k.val v.val ∧ i = slot h n k := by
  constructor
  · rintro ⟨n',v',t,b⟩
    obtain ⟨rfl,rfl⟩ := (pair_eq h).mp t
    exact b
  · exact fun t => ⟨n,v,rfl,t⟩

theorem row_in : RelIn M (row h) := Indexed.flip h (Principal.fst_in h)
theorem constant_in (side a : Bool) : RelIn M (fun _ j => constant h side a j) := by
  have r : ∀ (P : Prop) (k : O M), RelIn M (fun _ j => j = k ∧ P) := by
    intro P k
    by_cases u : P
    · refine rel_by h _ (.eq 0 3) (fun _ => k.val) ?_
      exact fun _ y t => ⟨fun e => ⟨Subtype.ext e,u⟩,fun e => congrArg Subtype.val e.1⟩
    · exact ⟨M.empty,fun _ _ => ⟨fun v => False.elim (h.empty_spec _ v),fun e => False.elim (u e.2)⟩⟩
  exact Indexed.union h (r _ _) (Indexed.union h (r _ _) (r _ _))

theorem port_in (a b : O M) {P : Wire M} (m : RelIn M P) :
    RelIn M (fun i j => ∃ k, j = port h a b k ∧ P i k) := by
  obtain ⟨G,e⟩ := Indexed.flip h (tag h a (tag h b (Indexed.flip h m)))
  refine ⟨G,fun i j => (e i j).trans ?_⟩
  constructor
  · rintro ⟨_,rfl,k,rfl,v⟩
    exact ⟨k,rfl,v⟩
  · rintro ⟨k,rfl,v⟩
    exact ⟨_,rfl,k,rfl,v⟩

theorem bit_in (W : M.obj) (a : Bool) : RelIn M (bit h W a) := by
  let b := if a then M.one else M.empty
  have c : b = M.one ↔ a = true := by cases a <;> simp [b,h.zero_ne_one]
  let q := someQ (someQ (both (Syntax.index 5 1 0 3)
    (both (either (.mem 2 1) (.eq 2 1)) (equiv (cell 6 0 2) (.eq 7 8)))))
  refine rel_by h _ q (push M.omega (push W (push b fun _ => M.one))) ?_
  intro i j t
  unfold q
  simp only [some_ok,both_ok,either_ok,eq_ok,mem_ok,equiv_ok,cell_ok _ h,push,c]
  constructor
  · rintro ⟨n,v,u,m,z⟩
    rw [index_ok h _ _ _ _ _ rfl] at u
    let x : O M := ⟨n,u.1⟩
    let y : O M := ⟨v,u.2.1⟩
    exact ⟨x,y,Subtype.ext (Address.index_unique h u (Indexed.index h x y)),
      m.imp_right (fun g => Subtype.ext g),z⟩
  · rintro ⟨n,v,rfl,m,z⟩
    exact ⟨_,_,(index_ok h _ _ _ _ _ rfl).mpr (Indexed.index h n v),
      m.imp_right (congrArg Subtype.val),z⟩
end Brief824.Game
