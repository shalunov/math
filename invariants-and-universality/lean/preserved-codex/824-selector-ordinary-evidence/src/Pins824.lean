import SameGraph824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
open IU16410
namespace Brief824.Bad
open Indexed UnionCode Approx Syntax
universe u
variable {M : Sets.{u}} (h : ZF M)

/-- d=true reads x twice. With d=false the second coordinate is fixed at r.
The Boolean sign distinguishes the assertion from its negation. -/
def forced (r : M.obj) (d sign value : Bool) (i : O M) :=
  (sign = value ∧ i = pair h (two h) (zero h)) ∨
  (d = false ∧ ∃ k, i = pair h (one h) k ∧ (onBit M r k ↔ value = true))

def sync (d : Bool) (i j : O M) :=
  d = true ∧ (∃ k, i = pair h (zero h) k ∧ j = pair h (one h) k)

def realizes (D : System M) (p r : M.obj) (d sign : Bool) :=
  records M p D.edges ∧
  (∀ i, Holds M D.gates i ↔ gate M i) ∧
  (∀ i j, Arc M D.equal i j ↔ sync h d i j) ∧
  (∀ i, Holds M D.yes i ↔ forced h r d sign true i) ∧
  (∀ i, Holds M D.no i ↔ forced h r d sign false i)

include h in
theorem switch (P : Prop) {A : O M → Prop} (a : SetIn M A) :
    SetIn M (fun i => P ∧ A i) := by
  by_cases p : P
  · simpa only [p,true_and] using a
  · exact ⟨M.empty,fun i e => False.elim (h.empty_spec i e),
      fun i => ⟨fun e => False.elim (h.empty_spec _ e),fun e => False.elim (p e.1)⟩⟩

include h in
theorem tagSet (a : O M) {A : O M → Prop} (s : SetIn M A) :
    SetIn M (fun i => ∃ k, i = pair h a k ∧ A k) := by
  obtain ⟨S,_,e⟩ := s
  refine set_by h _ (someQ (both (Syntax.index 2 3 0 1) (.mem 0 4)))
    (push M.omega (push a.val fun _ => S)) ?_
  intro x
  rw [some_ok]
  constructor
  · rintro ⟨k,t⟩
    rw [both_ok,index_ok h _ _ _ _ _ rfl,mem_ok] at t
    let y : O M := ⟨k,t.1.2.1⟩
    exact ⟨y,Subtype.ext (Address.index_unique h t.1 (Indexed.index h a y)),(e y).mp t.2⟩
  · rintro ⟨k,rfl,v⟩
    refine ⟨k.val,?_⟩
    rw [both_ok,index_ok h _ _ _ _ _ rfl,mem_ok]
    exact ⟨Indexed.index h _ _,(e _).mpr v⟩

theorem pins {r : M.obj} (rr : real M r) (d sign value : Bool) :
    SetIn M (forced h r d sign value) := by
  have s : SetIn M (fun i => i = pair h (two h) (zero h)) := by
    refine set_by h _ (.eq 0 1) (fun _ => (pair h (two h) (zero h)).val) ?_
    exact fun i => ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
  have u : SetIn M (onBit M r) := by
    refine set_by h _ (cell 1 0 2) (push r fun _ => M.one) ?_
    intro i
    rw [cell_ok _ h]
    exact h.cell_app rr i.property _
  have t : SetIn M (fun i => (onBit M r i ↔ value = true)) := by
    cases value
    · simpa using disc h u
    · simpa using u
  exact bothSet h (switch h (sign = value) s) (switch h (d = false) (tagSet h (one h) t))

theorem links (d : Bool) : RelIn M (sync h d) := by
  cases d
  · exact ⟨M.empty,fun i j => ⟨fun e => False.elim (h.empty_spec _ e),fun e => by cases e.1⟩⟩
  · obtain ⟨E,e⟩ := tagged h (zero h) (one h) (diag h)
    refine ⟨E,fun i j => (e i j).trans ?_⟩
    constructor
    · rintro ⟨k,u,l,v,rfl⟩
      exact ⟨rfl,k,u,v⟩
    · rintro ⟨_,k,u,v⟩
      exact ⟨k,u,k,v,rfl⟩

theorem system {p r : M.obj} (rp : real M p) (rr : real M r) (d sign : Bool) :
    ∃ D, realizes h D p r d sign := by
  obtain ⟨E,e⟩ := h.graph_exists rp
  obtain ⟨_,G,g⟩ := Circuit.labels_exist h rp rr
  obtain ⟨A,_,a⟩ := pins h rr d sign true
  obtain ⟨B,_,b⟩ := pins h rr d sign false
  obtain ⟨L,l⟩ := links h (M := M) d
  exact ⟨⟨G,E,L,A,B⟩,e,fun i => g.2 i.val,l,a,b⟩
end Brief824.Bad
