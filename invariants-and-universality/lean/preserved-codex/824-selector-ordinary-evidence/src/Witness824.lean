import Pins824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
open IU16410
namespace Brief824.Bad
open Indexed UnionCode Approx Syntax
universe u
variable {M : Sets.{u}} (h : ZF M) {D : System M} {p r V : M.obj} {d sign : Bool}

def input (M : Sets.{u}) (d : Bool) (x r : M.obj) := if d then x else r

def exampleAt (M : Sets.{u}) (p r : M.obj) (d sign : Bool) :=
  ∃ x, real M x ∧ (I M p x (input M d x r) ↔ sign = true)

theorem first (V : M.obj) : ∃ x, real M x ∧ ∀ k,
    (Holds M V (pair h (zero h) k) ↔ onBit M x k) := by
  obtain ⟨A,_,a⟩ := sectionIn h (zero h) V
  obtain ⟨x,rx,t⟩ := h.characteristic (.mem 0 1) (fun _ => A)
  exact ⟨x,rx,fun k => (a k).symm.trans (t _ k.property).symm⟩

theorem prescription (u : realizes h D p r d sign) (s : sat D V)
    (i : O M) (value : Bool) (f : forced h r d sign value i) :
    Holds M V i ↔ value = true := by
  cases value
  · exact ⟨fun t => False.elim ((s.2 _ i.property).2.1 ((u.2.2.2.2 _).mpr f) t),
      fun t => by cases t⟩
  · exact ⟨fun _ => rfl,fun _ => (s.2 _ i.property).1 ((u.2.2.2.1 _).mpr f)⟩

theorem second (u : realizes h D p r d sign) (s : sat D V)
    {x : M.obj} (a : ∀ k, Holds M V (pair h (zero h) k) ↔ onBit M x k) (k : O M) :
    Holds M V (pair h (one h) k) ↔ onBit M (input M d x r) k := by
  cases d
  · by_cases e : onBit M r k
    · exact (prescription h u s _ true (.inr ⟨rfl,k,rfl,iff_of_true e rfl⟩)).trans
        (iff_of_true rfl e)
    · exact (prescription h u s _ false (.inr ⟨rfl,k,rfl,iff_of_false e Bool.false_ne_true⟩)).trans
        (iff_of_false Bool.false_ne_true e)
  · have t := (u.2.2.1 _ _).mpr (show sync h true (pair h (zero h) k) (pair h (one h) k)
        from ⟨rfl,k,rfl,rfl⟩)
    exact ((s.2 _ (pair h (zero h) k).property).2.2.1 _ (pair h (one h) k).property t).symm.trans
      (a k)

theorem read (u : realizes h D p r d sign) (s : sat D V)
    {x : M.obj} (a : ∀ k, Holds M V (pair h (zero h) k) ↔ onBit M x k) :
    Circuit.correct M p x (input M d x r) V := by
  refine ⟨s.1,?_⟩
  intro b k i idx'
  let j : O M := ⟨k,idx'.2.1⟩
  have oz : M.mem M.empty M.two := h.zero_le (h.succ_nat h.zero_nat)
  have oo : M.mem M.one M.two := (h.succ_iff ..).mpr (.inl rfl)
  have ne := h.zero_ne_one
  by_cases z : b = M.empty
  · subst b
    rw [Address.index_unique h idx' (Indexed.index h (zero h) j)]
    have e := a j
    unfold Holds onBit at e
    change M.mem _ V ↔ M.app x k = M.one at e
    grind
  by_cases o : b = M.one
  · subst b
    rw [Address.index_unique h idx' (Indexed.index h (one h) j)]
    have e := second h u s a j
    unfold Holds onBit at e
    change M.mem _ V ↔ M.app (input M d x r) k = M.one at e
    grind
  · have g : ¬ M.mem b M.two := fun t => (h.bool_choice t).elim z o
    have gi := (u.2.1 ⟨i,idx'.2.2.1⟩).mpr ⟨b,k,idx',g⟩
    simp only [z,o,g,false_and,false_or,not_false_eq_true,true_and]
    rw [(s.2 _ idx'.2.2.1).2.2.2 gi]
    constructor
    · intro q l il vl
      exact q l (s.1 l vl) ((u.1 _ _ idx'.2.2.1 (s.1 l vl)).mpr il) vl
    · exact fun q l nl il => q _ ((u.1 _ _ idx'.2.2.1 nl).mp il)

theorem solution_example (u : realizes h D p r d sign) (cp : code M p)
    (rr : real M r) (s : sat D V) : exampleAt M p r d sign := by
  obtain ⟨x,rx,a⟩ := first h V
  have y : real M (input M d x r) := by cases d;exact rr;exact rx
  exact ⟨x,rx,(emitted h cp rx y (read h u s a) (zero h)).trans
    (prescription h u s _ sign (.inl ⟨rfl,rfl⟩))⟩
end Brief824.Bad
