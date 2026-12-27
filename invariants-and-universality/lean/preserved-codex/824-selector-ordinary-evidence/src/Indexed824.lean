import Abacus824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
open IU16410
namespace Brief824.Indexed
universe u
variable {M : Sets.{u}}
/-- All of the model's natural numbers, including the nonstandard ones. -/
abbrev O (M : Sets.{u}) := {i : M.obj // nat M i}

def zero (h : ZF M) : O M := ⟨M.empty,h.zero_nat⟩
def next (h : ZF M) (i : O M) : O M := ⟨_,h.succ_nat i.property⟩
def one (h : ZF M) := next h (zero h)
def two (h : ZF M) := next h (one h)
def three (h : ZF M) := next h (two h)
def four (h : ZF M) := next h (three h)

/-- Unique definable address. This notation only selects a witness to
the internal pairing formula whose existence and uniqueness were proved. -/
noncomputable def pair (h : ZF M) (i k : O M) : O M :=
  let t := Address.index_total h i.property k.property
  ⟨Classical.choose t,(Classical.choose_spec t).2.2.1⟩

def Holds (M : Sets.{u}) (U : M.obj) (x : O M) := M.mem x.val U
def Arc (M : Sets.{u}) (E : M.obj) (x y : O M) := M.atPair E x.val y.val
def SetIn (M : Sets.{u}) (P : O M → Prop) :=
  ∃ S, M.sub S M.omega ∧ ∀ x : O M, Holds M S x ↔ P x
def RelIn (M : Sets.{u}) (P : O M → O M → Prop) :=
  ∃ E, ∀ x y : O M, Arc M E x y ↔ P x y

variable (h : ZF M)
theorem index (i k : O M) : idx M i.val k.val (pair h i k).val :=
  Classical.choose_spec (Address.index_total h i.property k.property)

theorem pair_eq {i j a b : O M} :
    pair h i j = pair h a b ↔ i = a ∧ j = b := by
  constructor
  · intro e
    have u := index h i j
    rw [e] at u
    obtain ⟨x,y⟩ := Address.unique h u (index h a b)
    exact ⟨Subtype.ext x,Subtype.ext y⟩
  · rintro ⟨rfl,rfl⟩
    rfl
theorem decompose (x : O M) : ∃ a b, x = pair h a b := by
  obtain ⟨i,j,p⟩ := Address.address h _ x.property
  exact ⟨⟨i,p.1⟩,⟨j,p.2.1⟩,Subtype.ext (Address.index_unique h p (index h ⟨i,p.1⟩ ⟨j,p.2.1⟩))⟩

theorem numbers :
    zero h ≠ one h ∧ zero h ≠ two h ∧ zero h ≠ three h ∧ zero h ≠ four h ∧
    one h ≠ two h ∧ one h ≠ three h ∧ one h ≠ four h ∧
    two h ≠ three h ∧ two h ≠ four h ∧ three h ≠ four h := by
  have z : ∀ i : O M, zero h ≠ next h i := by
    intro i e
    have q := congrArg Subtype.val e
    have a : M.mem i.val (next h i).val := (h.succ_iff ..).mpr (.inl rfl)
    rw [← q] at a
    exact h.empty_spec _ a
  have n : ∀ a b : O M, a ≠ b → next h a ≠ next h b :=
    fun a b u e => u (Subtype.ext (Path.succ_inj h a.property b.property (congrArg Subtype.val e)))
  exact ⟨z _,z _,z _,z _,n _ _ (z _),n _ _ (z _),n _ _ (z _),
    n _ _ (n _ _ (z _)),n _ _ (n _ _ (z _)),n _ _ (n _ _ (n _ _ (z _)))⟩

theorem notbit {i : O M} (z : i ≠ zero h) (o : i ≠ one h) : ¬ M.mem i.val M.two :=
  fun e => (h.bool_choice e).elim (fun a => z (Subtype.ext a)) (fun b => o (Subtype.ext b))

open Syntax
include h
theorem set_by (P : O M → Prop) (q : Formula) (s : Nat → M.obj)
    (v : ∀ x : O M, q.holds M.mem (push x.val s) ↔ P x) : SetIn M P := by
  obtain ⟨S,hs⟩ := h.separation q s M.omega
  exact ⟨S,fun _ e => ((hs _).mp e).1,fun x => (hs x.val).trans
    ⟨fun e => (v x).mp e.2,fun p => ⟨x.property,(v x).mpr p⟩⟩⟩

theorem rel_by (P : O M → O M → Prop) (q : Formula) (s : Nat → M.obj)
    (v : ∀ x y : O M, ∀ t, q.holds M.mem (push y.val (push x.val (push t s))) ↔ P x y) :
    RelIn M P := by
  let body := someQ (someQ (both (ord 2 1 0) q))
  obtain ⟨E,e⟩ := h.separation body s (M.power (M.power M.omega))
  refine ⟨E,fun x y => ?_⟩
  unfold Arc Sets.atPair
  rw [e]
  unfold body
  rw [some_ok]
  constructor
  · rintro ⟨_,a,ha⟩
    obtain ⟨b,hb⟩ := (some_ok ..).mp ha
    rw [both_ok,ord_ok _ h] at hb
    have eq : M.ordered x.val y.val = M.ordered a b := hb.1
    obtain ⟨rfl,rfl⟩ := h.ordered_inj eq
    exact (v x y _).mp hb.2
  · intro u
    exact ⟨h.ordered_in x.property y.property,x.val,(some_ok ..).mpr
      ⟨y.val,(both_ok ..).mpr ⟨(ord_ok _ h ..).mpr rfl,(v x y _).mpr u⟩⟩⟩

theorem union {P Q : O M → O M → Prop} (a : RelIn M P) (b : RelIn M Q) :
    RelIn M (fun i j => P i j ∨ Q i j) := by
  obtain ⟨A,e⟩ := a
  obtain ⟨B,f⟩ := b
  refine rel_by h _ (either (cell 3 1 0) (cell 4 1 0)) (push A fun _ => B) ?_
  intro x y t
  rw [either_ok,cell_ok _ h,cell_ok _ h]
  exact or_congr (e _ _) (f _ _)

omit h in
theorem raw (E : M.obj) : RelIn M (Arc M E) := ⟨E,fun _ _ => Iff.rfl⟩

theorem diag : RelIn M (fun i j => i = j) := by
  refine rel_by h _ (.eq 1 0) (fun _ => M.empty) ?_
  intro x y t
  exact ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩

theorem tag (a : O M) {P : O M → O M → Prop} (p : RelIn M P) :
    RelIn M (fun i j => ∃ k, i = pair h a k ∧ P k j) := by
  obtain ⟨E,e⟩ := p
  refine rel_by h _ (someQ (both (Syntax.index 4 5 0 2) (cell 6 0 1)))
    (push M.omega (push a.val fun _ => E)) ?_
  intro x y t
  rw [some_ok]
  constructor
  · rintro ⟨k,q⟩
    rw [both_ok,index_ok h _ _ _ _ _ rfl,cell_ok _ h] at q
    let z : O M := ⟨k,q.1.2.1⟩
    exact ⟨z,Subtype.ext (Address.index_unique h q.1 (index h a z)),(e z y).mp q.2⟩
  · rintro ⟨k,rfl,p'⟩
    refine ⟨k.val,?_⟩
    rw [both_ok,index_ok h _ _ _ _ _ rfl,cell_ok _ h]
    exact ⟨index h a k,(e _ _).mpr p'⟩

theorem flip {P : O M → O M → Prop} (p : RelIn M P) :
    RelIn M (fun i j => P j i) := by
  obtain ⟨E,e⟩ := p
  refine rel_by h _ (cell 3 0 1) (fun _ => E) ?_
  intro x y t
  rw [cell_ok _ h]
  exact e y x

theorem tagged (a b : O M) {P : O M → O M → Prop} (p : RelIn M P) :
    RelIn M (fun i j => ∃ k, i = pair h a k ∧ ∃ l, j = pair h b l ∧ P k l) :=
  tag h a (flip h (tag h b (flip h p)))

theorem disc {P : O M → Prop} (a : SetIn M P) :
    SetIn M (fun i => ¬ P i) := by
  obtain ⟨S,_,e⟩ := a
  exact set_by h _ (neg (.mem 0 1)) (fun _ => S) fun x => not_congr (e x)
theorem bothSet {P Q : O M → Prop} (a : SetIn M P) (b : SetIn M Q) :
    SetIn M (fun i => P i ∨ Q i) := by
  obtain ⟨S,_,e⟩ := a
  obtain ⟨T,_,f⟩ := b
  refine set_by h _ (either (.mem 0 1) (.mem 0 2)) (push S fun _ => T) ?_
  intro x
  rw [either_ok]
  exact or_congr (e x) (f x)

theorem sectionIn (a : O M) (S : M.obj) : SetIn M (fun i => Holds M S (pair h a i)) := by
  refine set_by h _ (someQ (both (Syntax.index 2 3 1 0) (.mem 0 4)))
    (push M.omega (push a.val fun _ => S)) ?_
  intro x
  rw [some_ok]
  constructor
  · rintro ⟨k,t⟩
    rw [both_ok,index_ok h _ _ _ _ _ rfl,mem_ok] at t
    have e : k = (pair h a x).val := Address.index_unique h t.1 (index h a x)
    unfold Holds
    rw [← e]
    exact t.2
  · intro e
    refine ⟨(pair h a x).val,?_⟩
    rw [both_ok,index_ok h _ _ _ _ _ rfl,mem_ok]
    exact ⟨index h a x,e⟩
end Brief824.Indexed
