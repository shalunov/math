import XorPair824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run Relative
universe u
variable {M : Sets.{u}} (h : ZF M)
variable {W F D : M.obj}

/-- Addresses of all finite cylinders in the ith open set. The family F can
contain arbitrary sets, since only its actual binary words are used. -/
def openRows (M : Sets.{u}) (W F : M.obj) (i j : O M) :=
  ∃ n v, idx M n v j.val ∧ ∃ s, M.mem s (M.app F i.val) ∧ M.Map s n M.two ∧
    pattern M W n v s

include h
theorem open_rows_in (W : M.obj) (m : M.Map F M.omega D) :
    RelIn M (openRows M W F) := by
  -- Inside the innermost quantifier the slots are
  -- bit, s, v, n, U, j, i, spare, omega, two, one, W, F.
  let a := push M.omega (push M.two (push M.one (push W fun _ => F)))
  let q := someQ (both (cell 8 2 0) (someQ (someQ (both (Syntax.index 6 1 0 3)
    (someQ (both (.mem 0 3) (both (mapGraph 0 2 8)
      (.all (.imp (.mem 0 3) (equiv (cell 11 2 0) (cell 1 0 10)))))))))))
  refine rel_by h _ q a ?_
  intro i j t
  simp only [q,some_ok,both_ok,cell_ok _ h,push,a,h.cell_app m i.property,exists_eq_left']
  refine exists_congr fun n => exists_congr fun v => ?_
  rw [index_ok h _ _ _ _ _ rfl]
  refine and_congr Iff.rfl (exists_congr fun s => ?_)
  simp only [mem_ok,mapGraph_ok h,all_ok,imp_ok,equiv_ok,cell_ok _ h,push]
  refine and_congr Iff.rfl (and_congr_right fun ms => ?_)
  exact forall_congr' fun l => imp_congr_right fun b => iff_congr Iff.rfl (h.cell_app ms b _)

theorem open_rows_spec (d : Principal.dictionary M W) (i : O M) {x : M.obj} (rx : real M x)
    (F : M.obj) :
    (∃ j, openRows M W F i j ∧ Word.cylinder h x j) ↔ openCover M (M.app F i.val) x := by
  constructor
  · rintro ⟨j,⟨n,v,b,s,a,m,c⟩,u⟩
    obtain ⟨n',v',b',r⟩ := (Principal.cylinder h d x j).mp u
    obtain ⟨rfl,rfl⟩ := Address.unique h b b'
    refine ⟨s,n,a,b.1,m,?_⟩
    intro k p
    exact h.bit_present (rx.2 _ (h.lt_nat b.1 p)).1 (m.2 _ p).1
      ((r k p).symm.trans (c k p))
  · rintro ⟨s,n,a,nn,m,g⟩
    obtain ⟨v,nv,e⟩ := Word.real_marks h rx nn
    let j := pair h ⟨n,nn⟩ ⟨v,nv⟩
    have b : idx M n v j.val := Indexed.index h ⟨n,nn⟩ ⟨v,nv⟩
    have c : pattern M W n v x :=
      fun k p => (d _ _ nv (h.lt_nat nn p)).trans (e _ p)
    refine ⟨j,⟨n,v,b,s,a,m,?_⟩,(Principal.cylinder h d x j).mpr ⟨n,v,b,c⟩⟩
    intro k p
    rw [← g _ p]
    exact c _ p

/-- One real code for an entire internally indexed family of opens.
No choice of a separate Borel code for each row is needed. -/
theorem open_family_code (m : M.Map F M.omega D) :
    ∃ q, code M q ∧ ∀ x i, real M x → nat M i →
      (eval M q x x i ↔ openCover M (M.app F i) x) := by
  obtain ⟨W,d⟩ := Word.mark_table h
  have a := requirements h (left_code h) (Word.pos_rel h) (Word.neg_rel h)
  obtain ⟨q,b,e⟩ := export_code h (some_of h a (open_rows_in h W m))
  refine ⟨q,b,?_⟩
  intro x i rx ni
  exact (e ⟨M,same h,x,x,rx,rx⟩ ⟨i,ni⟩).trans (open_rows_spec h d ⟨i,ni⟩ rx F)

theorem open_event_code (U : M.obj) : denotesEvent M (openCover M U) := by
  obtain ⟨F,m,e⟩ := h.tabulate (D := M.omega) (Y := M.singleton U) (fun _ y => y = U)
    (.eq 0 3) (fun _ => U) (fun _ _ _ _ => Iff.rfl)
    (fun _ _ => ⟨U,(h.pair_spec ..).mpr (.inl rfl),rfl,fun _ g => g⟩)
  obtain ⟨q,c,a⟩ := open_family_code h m
  refine ⟨q,c,?_⟩
  intro x rx
  have b := a x _ rx h.zero_nat
  rw [e _ h.zero_nat] at b
  exact b
end Brief824.Degree
