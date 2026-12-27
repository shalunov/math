import PlainBorel824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
open IU16410
namespace Brief824
universe u
variable {M : Sets.{u}} (h : ZF M)
namespace Indexed
open Syntax
def compose (M : Sets.{u}) (A B : Wire M) : Wire M :=
  fun i j => ∃ k, A i k ∧ B k j

include h
theorem compose_in {A B : Wire M} (sa : RelIn M A) (sb : RelIn M B) :
    RelIn M (compose M A B) := by
  obtain ⟨a,e⟩ := sa
  obtain ⟨b,f⟩ := sb
  refine rel_by h _ (someQ (both (.mem 0 4) (both (cell 5 2 0) (cell 6 0 1))))
    (push M.omega (push a fun _ => b)) ?_
  intro x y t
  rw [some_ok]
  constructor
  · rintro ⟨k,u⟩
    rw [both_ok,mem_ok,both_ok,cell_ok _ h,cell_ok _ h] at u
    let z : O M := ⟨k,u.1⟩
    exact ⟨z,(e x z).mp u.2.1,(f z y).mp u.2.2⟩
  · rintro ⟨k,m,n⟩
    refine ⟨k.val,?_⟩
    rw [both_ok,mem_ok,both_ok,cell_ok _ h,cell_ok _ h]
    exact ⟨k.property,(e _ _).mpr m,(f _ _).mpr n⟩

theorem in_graph (a : O M) : RelIn M (fun i j => j = pair h a i) := by
  obtain ⟨E,e⟩ := flip h (tag h a (diag h))
  refine ⟨E,fun x y => (e x y).trans ?_⟩
  constructor
  · rintro ⟨k,rfl,rfl⟩
    rfl
  · exact fun q => ⟨x,q,rfl⟩
end Indexed

namespace UnionCode
open Indexed
variable (L : Lists M) (P N : Wire M)
/-- P and N specify required true and false outputs. The row for a new
test at i unions all its violations, then takes a single complement. -/
def substLists : Lists M where
  X := taggedRow h (zero h) L.X
  Y := taggedRow h (zero h) L.Y
  pos := fun a b =>
    liftEdge h (zero h) (zero h) L.pos a b ∨
    liftEdge h (one h) (zero h) (compose M N L.out) a b
  neg := fun a b =>
    liftEdge h (zero h) (zero h) L.neg a b ∨
    liftEdge h (one h) (zero h) (compose M P L.out) a b ∨
    liftEdge h (two h) (one h) Eq a b
  out := fun i j => j = pair h (two h) i

theorem stored_subst (s : stored L) (sp : RelIn M P) (sn : RelIn M N) :
    stored (substLists h L P N) := by
  obtain ⟨x,y,a,b,r⟩ := s
  exact ⟨tag h _ x,tag h _ y,union h (tagged h _ _ a)
    (tagged h _ _ (compose_in h sn r)),union h (tagged h _ _ b)
    (union h (tagged h _ _ (compose_in h sp r)) (tagged h _ _ (diag h))),in_graph h _⟩

theorem subst_wf (v : valid L) : valid (substLists h L P N) := by
  refine ⟨?_,fun _ => ⟨_,rfl,fun _ e => e⟩⟩
  intro S sub ne
  obtain ⟨U,su,hu⟩ := sectionIn h (zero h) S
  have n := numbers h
  by_cases u : U ≠ M.empty
  · obtain ⟨i,ui,m⟩ := v.1 U su u
    refine ⟨_,(hu _).mp ui,?_⟩
    intro y sy e
    obtain ⟨b,j,rfl⟩ := decompose h y
    simp only [deps,substLists,lift_iff] at e
    have t : b = zero h ∧ (L.pos i j ∨ L.neg i j) := by grind
    rw [t.1] at sy
    exact m j ((hu _).mpr sy) t.2
  have no : ∀ j, ¬ Holds M S (pair h (zero h) j) :=
    fun j s => u (h.ne_empty ((hu j).mpr s))
  by_cases c : ∃ i, Holds M S (pair h (one h) i)
  · obtain ⟨i,si⟩ := c
    refine ⟨_,si,?_⟩
    intro y sy e
    obtain ⟨b,j,rfl⟩ := decompose h y
    simp only [deps,substLists,lift_iff] at e
    have t : b = zero h := by grind
    rw [t] at sy
    exact no j sy
  obtain ⟨x,hx⟩ := h.inhabited_of_ne ne
  refine ⟨⟨x,sub _ hx⟩,hx,?_⟩
  intro y sy e
  obtain ⟨a,i,q⟩ := decompose h ⟨x,sub _ hx⟩
  obtain ⟨b,j,rfl⟩ := decompose h y
  rw [q] at e
  simp only [deps,substLists,lift_iff] at e
  have t : b = zero h ∨ b = one h := by grind
  rcases t with rfl|rfl
  · exact no j sy
  · exact c ⟨j,sy⟩

variable {L P N} {x y V : M.obj}
theorem source_terms (s : solves (substLists h L P N) x y V) (i : O M) :
    Holds M V (pair h (zero h) i) ↔
    clause L x y (fun j => Holds M V (pair h (zero h) j)) i := by
  have n := numbers h
  rw [s.2,clause,clause]
  simp only [substLists,taggedRow_iff,true_and]
  apply or_congr_right
  apply or_congr_right
  apply or_congr
  · constructor
    · rintro ⟨t,e,v⟩
      obtain ⟨b,j,rfl⟩ := decompose h t
      simp only [lift_iff] at e
      have q : b = zero h ∧ L.pos i j := by grind
      rw [q.1] at v
      exact ⟨j,q.2,v⟩
    · rintro ⟨j,e,v⟩
      exact ⟨_,.inl ⟨_,rfl,_,rfl,e⟩,v⟩
  · constructor
    · rintro ⟨t,e,v⟩
      obtain ⟨b,j,rfl⟩ := decompose h t
      simp only [lift_iff] at e
      have q : b = zero h ∧ L.neg i j := by grind
      rw [q.1] at v
      exact ⟨j,q.2,v⟩
    · rintro ⟨j,e,v⟩
      exact ⟨_,.inl ⟨_,rfl,_,rfl,e⟩,v⟩

theorem bad_terms (s : solves (substLists h L P N) x y V) (i : O M) :
    Holds M V (pair h (one h) i) ↔
    (∃ j, compose M N L.out i j ∧ Holds M V (pair h (zero h) j)) ∨
    ∃ j, compose M P L.out i j ∧ ¬ Holds M V (pair h (zero h) j) := by
  have n := numbers h
  rw [s.2,clause]
  simp only [substLists,taggedRow_iff]
  constructor
  · rintro (⟨k,e,_⟩|⟨k,e,_⟩|⟨k,e,p⟩|⟨k,e,p⟩)
    · grind
    · grind
    · obtain ⟨b,j,rfl⟩ := decompose h k
      simp only [lift_iff] at e
      have q : b = zero h ∧ compose M N L.out i j := by grind
      rw [q.1] at p
      exact .inl ⟨j,q.2,p⟩
    · obtain ⟨b,j,rfl⟩ := decompose h k
      simp only [lift_iff] at e
      have q : b = zero h ∧ compose M P L.out i j := by grind
      rw [q.1] at p
      exact .inr ⟨j,q.2,p⟩
  · rintro (⟨j,e,v⟩|⟨j,e,v⟩)
    · exact .inr (.inr (.inl ⟨_,.inr ⟨_,rfl,_,rfl,e⟩,v⟩))
    · exact .inr (.inr (.inr ⟨_,.inr (.inl ⟨_,rfl,_,rfl,e⟩),v⟩))

theorem output_term (s : solves (substLists h L P N) x y V) (i : O M) :
    Holds M V (pair h (two h) i) ↔ ¬ Holds M V (pair h (one h) i) := by
  have n := numbers h
  rw [s.2,clause]
  simp only [substLists,taggedRow_iff]
  constructor
  · rintro (⟨k,e,_⟩|⟨k,e,_⟩|⟨k,e,_⟩|⟨k,e,v⟩)
    · grind
    · grind
    · obtain ⟨b,j,rfl⟩ := decompose h k
      simp only [lift_iff] at e
      grind
    · obtain ⟨b,j,rfl⟩ := decompose h k
      simp only [lift_iff] at e
      have q : b = one h ∧ i = j := by grind
      rw [q.1,← q.2] at v
      exact v
  · exact fun v => .inr (.inr (.inr ⟨_,.inr (.inr ⟨_,rfl,_,rfl,rfl⟩),v⟩))
end UnionCode
end Brief824
