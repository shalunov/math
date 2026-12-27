import Ordinary824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
open IU16410
namespace Brief824.Approx
open Indexed Syntax
universe u v
variable {M : Sets.{u}} {N : Sets.{v}} (h : ZF M)

/-- A countable system with free Boolean variables, NOR equations,
synchronization constraints, and both prescribed truth values. -/
structure System (M : Sets.{u}) where
  gates : M.obj
  edges : M.obj
  equal : M.obj
  yes : M.obj
  no : M.obj

def sat (D : System M) (V : M.obj) := M.sub V M.omega ∧ ∀ i, nat M i →
  (M.mem i D.yes → M.mem i V) ∧ (M.mem i D.no → ¬ M.mem i V) ∧
  (∀ j, nat M j → M.atPair D.equal i j → (M.mem i V ↔ M.mem j V)) ∧
  (M.mem i D.gates → (M.mem i V ↔ ∀ j, nat M j → M.atPair D.edges i j → ¬ M.mem j V))

def works (M : Sets.{u}) (W : M.obj) :=
  (∃ v, nat M v ∧ ∀ j, nat M j → ¬ M.atPair W v j) ∧
  ∀ i k, nat M i → nat M k → ∃ v, nat M v ∧
    ∀ j, nat M j → (M.atPair W v j ↔ i = j ∨ M.atPair W k j)

include h in
theorem dictionary : ∃ W, works M W := by
  obtain ⟨W,e⟩ := Word.mark_table h
  refine ⟨W,⟨_,h.zero_nat,fun j nj m =>
    Word.mark0 h j ((e _ _ h.zero_nat nj).mp m)⟩,?_⟩
  intro i k ni nk
  obtain ⟨u,t⟩ := Address.index_total h ni nk
  refine ⟨_,h.succ_nat t.2.2.1,fun j nj => ?_⟩
  rw [e _ _ (h.succ_nat t.2.2.1) nj,Word.cons h t,e _ _ nk nj]

theorem upward (j : Inner N M) {W : N.obj} (w : works N W) : works M (j.i W) := by
  obtain ⟨⟨a,na,e⟩,cons⟩ := w
  refine ⟨⟨_,(j.nat_iff a).mpr na,?_⟩,?_⟩
  · intro x nx
    obtain ⟨b,nb,rfl⟩ := j.nat_back nx
    rw [j.at_pair]
    exact e b nb
  · intro i k ni nk
    obtain ⟨b,nb,rfl⟩ := j.nat_back ni
    obtain ⟨c,nc,rfl⟩ := j.nat_back nk
    obtain ⟨d,nd,s⟩ := cons b c nb nc
    refine ⟨_,(j.nat_iff _).mpr nd,?_⟩
    intro x nx
    obtain ⟨y,ny,rfl⟩ := j.nat_back nx
    rw [j.at_pair,j.eq_iff,j.at_pair,s _ ny]

include h
theorem select {W : M.obj} (w : works M W) (V : M.obj) : ∀ n, nat M n →
    ∃ v, nat M v ∧ ∀ i, nat M i → (M.atPair W v i ↔ M.mem i n ∧ M.mem i V) := by
  let q := someQ (both (.mem 0 2) (.all (.imp (.mem 0 3)
    (equiv (cell 4 1 0) (both (.mem 0 2) (.mem 0 5))))))
  refine h.omega_induction _ q (push M.omega (push W fun _ => V)) ?_ ?_ ?_
  · intro n
    simp only [q,some_ok,both_ok,mem_ok,all_ok,imp_ok,equiv_ok,cell_ok _ h,push,nat]
  · obtain ⟨a,na,e⟩ := w.1
    exact ⟨a,na,fun i ni => ⟨fun u => False.elim (e i ni u),fun u => False.elim (h.empty_spec _ u.1)⟩⟩
  intro n nn p
  obtain ⟨v,nv,u⟩ := p
  by_cases m : M.mem n V
  · obtain ⟨t,nt,e⟩ := w.2 n v nn nv
    refine ⟨t,nt,fun i ni => ?_⟩
    rw [e _ ni,u _ ni,h.succ_iff]
    grind
  · refine ⟨v,nv,fun i ni => ?_⟩
    rw [u _ ni,h.succ_iff]
    grind

/-- The next approximation has room for a true child of every
already listed false NOR gate. -/
def extend (D : System M) (W n v m u : M.obj) :=
  M.mem n m ∧ ∀ i, M.mem i n →
    (M.atPair W v i ↔ M.atPair W u i) ∧
    (M.mem i D.yes → M.atPair W u i) ∧ (M.mem i D.no → ¬ M.atPair W u i) ∧
    (∀ j, M.mem j m → M.atPair D.equal i j → (M.atPair W u i ↔ M.atPair W u j)) ∧
    (M.mem i D.gates → (M.atPair W u i ↔
      ∀ j, M.mem j m → M.atPair D.edges i j → ¬ M.atPair W u j))
def presents (D : System M) (W E : M.obj) :=
  ∀ n v m u x y, idx M n v x → idx M m u y →
    (M.atPair E x y ↔ extend D W n v m u)

theorem build (D : System M) (W : M.obj) : ∃ E, presents D W E := by
  -- at i the stack is i,u,m,v,n,y,x,t,omega,W,yes,no,equal,gates,edges
  let body := both (.mem 3 1) (.all (.imp (.mem 0 4)
    (both (equiv (cell 9 3 0) (cell 9 1 0))
    (both (.imp (.mem 0 10) (cell 9 1 0))
    (both (.imp (.mem 0 11) (neg (cell 9 1 0)))
    (both (.all (.imp (.mem 0 3) (.imp (cell 13 1 0) (equiv (cell 10 2 1) (cell 10 2 0)))))
      (.imp (.mem 0 13) (equiv (cell 9 1 0)
        (.all (.imp (.mem 0 3) (.imp (cell 15 1 0) (neg (cell 10 2 0)))))))))))))
  let q := someQ (someQ (someQ (someQ (both (Syntax.index 7 3 2 5)
    (both (Syntax.index 7 1 0 4) body)))))
  let s := push M.omega (push W (push D.yes (push D.no (push D.equal (push D.gates fun _ => D.edges)))))
  let P := fun x y : O M => ∃ n v m u, idx M n v x.val ∧ idx M m u y.val ∧ extend D W n v m u
  have r : RelIn M P := by
    refine rel_by h _ q s ?_
    intro x y t
    unfold q
    simp only [some_ok,both_ok]
    apply exists_congr
    intro n
    apply exists_congr
    intro v
    apply exists_congr
    intro m
    apply exists_congr
    intro u
    rw [index_ok h _ _ _ _ _ rfl,index_ok h _ _ _ _ _ rfl]
    simp only [body,both_ok,mem_ok,all_ok,imp_ok,equiv_ok,cell_ok _ h,neg_ok,s,push,extend]
  obtain ⟨E,e⟩ := r
  refine ⟨E,?_⟩
  intro n v m u x y a b
  rw [show M.atPair E x y ↔ P ⟨x,a.2.2.1⟩ ⟨y,b.2.2.1⟩ from e ⟨x,a.2.2.1⟩ ⟨y,b.2.2.1⟩]
  constructor
  · rintro ⟨i,j,k,l,p,q',r'⟩
    obtain ⟨rfl,rfl⟩ := Address.unique h a p
    obtain ⟨rfl,rfl⟩ := Address.unique h b q'
    exact r'
  · exact fun t => ⟨_,_,_,_,a,b,t⟩
end Brief824.Approx
