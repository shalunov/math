import NodeCodes824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

open Relative
variable {A p i r f g : M.obj}
include h

theorem filter_edges (cp : code M p) (a : events M A) (i : M.obj) :
    ∃ B, events M B ∧ ∀ j x, nat M j → real M x →
      (event M (M.app B j) x ↔ edge M p i j ∧ event M (M.app A j) x) := by
  obtain ⟨q,b,l⟩ := bottom h
  obtain ⟨C,c⟩ := code_domain h
  obtain ⟨⟨_,m⟩,e⟩ := a
  let P := fun j y => (edge M p i j ∧ M.app A j = y) ∨ (¬edge M p i j ∧ q = y)
  let s := push M.omega (push M.one (push p (push i (push A fun _ => q))))
  let u := arc 3 4 5 6 2
  obtain ⟨B,t,z⟩ := h.tabulate (D := M.omega) (Y := C) P
    (either (both u (cell 7 2 0)) (both (neg u) (.eq 8 0))) s (by
      intro j nj y d
      have eq := arc_ok h (push y (push d (push j s))) 3 4 5 6 2 rfl rfl cp.1
      simp only [u,either_ok,both_ok,neg_ok,eq,cell_ok _ h,eq_ok,push,s,h.cell_app m nj,P]) (by
      intro j nj
      by_cases r : edge M p i j
      · exact ⟨_,(c _).mpr (e j nj),.inl ⟨r,rfl⟩,fun _ v => (v.resolve_right (fun k => k.1 r)).2.symm⟩
      · exact ⟨_,(c _).mpr b,.inr ⟨r,rfl⟩,fun _ v => (v.resolve_left (fun k => r k.1)).2.symm⟩)
  refine ⟨B,⟨⟨_,t⟩,fun _ nj => (c _).mp (t.2 _ nj).1⟩,?_⟩
  intro j x nj rx
  rcases z j nj with ⟨r,o⟩|⟨r,o⟩
  · rw [← o,and_iff_right r]
  · rw [← o]
    exact iff_of_false (l _ rx) (fun k => r k.1)

theorem null_children (z : choice M) (d : ∀ D, ∃ E, wellOrder M D E)
    (cp : code M p) (a : events M A) (cr : code M r)
    (u : ∀ j, nat M j → edge M p i j →
      coinNull M (fun x => event M r x ∧ event M (M.app A j) x)) :
    coinNull M (fun x => event M r x ∧
      ∃ j, nat M j ∧ edge M p i j ∧ event M (M.app A j) x) := by
  obtain ⟨B,e,t⟩ := filter_edges h cp a i
  obtain ⟨q,b,l⟩ := event_not h cr
  have k (j) (nj : nat M j) : aeLe M (event M (M.app B j)) (event M q) := by
    by_cases v : edge M p i j
    · exact null_sub (u j nj v) fun x rx g =>
        ⟨Classical.not_not.mp (mt (l x rx).mpr g.2),((t _ _ nj rx).mp g.1).2⟩
    · exact null_empty h fun x rx g => v ((t _ _ nj rx).mp g.1).1
  refine null_sub (sigma_bound h z d e b k) ?_
  rintro x rx ⟨w,j,nj,o⟩
  exact ⟨⟨j,nj,(t j x nj rx).mpr o⟩,fun y => (l x rx).mp y w⟩

theorem nor_row (e : nodeEvents M p f g A) {b k : M.obj} (v : idx M b k i)
    (s : ¬M.mem b M.two) {x : M.obj} (rx : real M x) :
    event M (M.app A i) x ↔ ¬∃ j, nat M j ∧ edge M p i j ∧ event M (M.app A j) x := by
  obtain ⟨U,u,t⟩ := e.2 x rx
  rw [t i v.2.2.1,u.2 _ _ _ v]
  have n : b ≠ M.empty := fun z => s (z.symm ▸ h.zero_le (one h).property)
  have o : b ≠ M.one := fun z => s (z.symm ▸ (h.succ_iff ..).mpr (.inl rfl))
  simp only [n,o,s,false_and,false_or,not_false_eq_true,true_and]
  constructor
  · exact fun a ⟨j,nj,r,l⟩ => a j r ((t _ nj).mp l)
  · rintro a j ⟨l,w,q⟩ b'
    exact a ⟨j,w.2.1,⟨l,w,q⟩,(t _ w.2.1).mpr b'⟩

theorem boolean_nor (z : choice M) (d : ∀ D, ∃ E, wellOrder M D E)
    (cp : code M p) (e : nodeEvents M p f g A) {b k : M.obj} (v : idx M b k i)
    (s : ¬M.mem b M.two) (cr : code M r) :
    aeLe M (event M r) (event M (M.app A i)) ↔
    ∀ j, nat M j → edge M p i j → coinNull M (fun x => event M r x ∧ event M (M.app A j) x) := by
  constructor
  · intro a j nj y
    exact null_sub a fun x rx t => ⟨t.1,fun b' => (nor_row h e v s rx).mp b' ⟨j,nj,y,t.2⟩⟩
  · intro a
    exact null_sub (null_children h z d cp e.1 cr a) fun x rx t =>
      ⟨t.1,Classical.not_not.mp (mt (nor_row h e v s rx).mpr t.2)⟩
end Brief824.Degree
