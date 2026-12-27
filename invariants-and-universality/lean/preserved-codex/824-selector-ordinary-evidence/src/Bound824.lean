import Approx824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
open IU16410
namespace Brief824.Approx
open Syntax
universe u
variable {M : Sets.{u}} (h : ZF M)
include h

theorem enlarge {k l : M.obj} (nk : nat M k) (nl : nat M l) :
    ∃ m, nat M m ∧ M.mem k m ∧ M.mem l m := by
  rcases h.omega_ord.2.2 k l nk nl with e|e|e
  · subst k
    have a := (h.succ_iff l l).mpr (.inl rfl)
    exact ⟨_,h.succ_nat nl,a,a⟩
  · exact ⟨_,h.succ_nat nl,(h.succ_iff ..).mpr (.inr e),(h.succ_iff ..).mpr (.inl rfl)⟩
  · exact ⟨_,h.succ_nat nk,(h.succ_iff ..).mpr (.inl rfl),(h.succ_iff ..).mpr (.inr e)⟩

theorem uniform (E V : M.obj) : ∀ n, nat M n →
    ∃ m, nat M m ∧ ∀ i, M.mem i n →
      (∃ j, nat M j ∧ M.atPair E i j ∧ M.mem j V) →
      ∃ j, M.mem j m ∧ M.atPair E i j ∧ M.mem j V := by
  let q := someQ (both (.mem 0 2) (.all (.imp (.mem 0 2)
    (.imp (someQ (both (.mem 0 4) (both (cell 5 1 0) (.mem 0 6))))
      (someQ (both (.mem 0 2) (both (cell 5 1 0) (.mem 0 6))))))))
  refine h.omega_induction _ q (push M.omega (push E fun _ => V)) ?_ ?_ ?_
  · intro n
    simp only [q,some_ok,both_ok,mem_ok,all_ok,imp_ok,cell_ok _ h,push,nat]
  · exact ⟨_,h.zero_nat,fun i hi => False.elim (h.empty_spec i hi)⟩
  intro n _ t
  obtain ⟨k,nk,p⟩ := t
  by_cases a : ∃ j, nat M j ∧ M.atPair E n j ∧ M.mem j V
  · obtain ⟨j,nj,e,v⟩ := a
    obtain ⟨m,nm,km,jm⟩ := enlarge h nk nj
    refine ⟨m,nm,?_⟩
    intro i u c
    rcases (h.succ_iff ..).mp u with rfl|b
    · exact ⟨_,jm,e,v⟩
    obtain ⟨l,lk,d⟩ := p _ b c
    exact ⟨_,Address.lt_trans h nm lk km,d⟩
  · refine ⟨k,nk,?_⟩
    intro i u c
    rcases (h.succ_iff ..).mp u with rfl|b
    · exact False.elim (a c)
    exact p i b c

theorem next {W V n v : M.obj} {D : System M} (s : sat D V) (w : works M W)
    (nn : nat M n) (agree : ∀ i, M.mem i n → (M.atPair W v i ↔ M.mem i V)) :
    ∃ m u, nat M m ∧ nat M u ∧ (∀ i, M.mem i m → (M.atPair W u i ↔ M.mem i V)) ∧
      extend D W n v m u := by
  obtain ⟨k,nk,f⟩ := uniform h D.edges V _ nn
  obtain ⟨m,nm,nm',km⟩ := enlarge h nn nk
  obtain ⟨u,nu,a⟩ := select h w V _ nm
  have e : ∀ i, M.mem i m → (M.atPair W u i ↔ M.mem i V) :=
    fun i b => (a i (h.lt_nat nm b)).trans (and_iff_right b)
  refine ⟨m,u,nm,nu,e,nm',?_⟩
  intro i b
  have ni := h.lt_nat nn b
  have im := Address.lt_trans h nm b nm'
  obtain ⟨y,z,sync,g⟩ := s.2 i ni
  rw [e _ im]
  refine ⟨agree _ b,y,z,?_,?_⟩
  · intro j jm ij
    rw [e _ jm]
    exact sync _ (h.lt_nat nm jm) ij
  intro gate
  rw [g gate]
  constructor
  · exact fun r j jm ij uj => r j (h.lt_nat nm jm) ij ((e _ jm).mp uj)
  · intro r j nj ij vj
    obtain ⟨l,lk,il,vl⟩ := f i b ⟨j,nj,ij,vj⟩
    have lm := Address.lt_trans h nm lk km
    exact r l lm il ((e _ lm).mpr vl)

theorem path_of_sat {D : System M} {W E V : M.obj}
    (w : works M W) (e : presents D W E) (s : sat D V) : Path.branch M M.omega E := by
  let q := someQ (someQ (both (index 3 1 0 2)
    (.all (.imp (.mem 0 2) (equiv (cell 5 1 0) (.mem 0 6))))))
  obtain ⟨A,p⟩ := h.separation q (push M.omega (push W fun _ => V)) M.omega
  have a : ∀ t, M.mem t A ↔ ∃ n v, idx M n v t ∧
      ∀ i, M.mem i n → (M.atPair W v i ↔ M.mem i V) := by
    intro t
    rw [p]
    have eq : q.holds M.mem (push t (push M.omega (push W fun _ => V))) ↔
        ∃ n v, idx M n v t ∧ ∀ i, M.mem i n → (M.atPair W v i ↔ M.mem i V) := by
      unfold q
      simp only [some_ok,both_ok,all_ok,imp_ok,equiv_ok,cell_ok _ h,mem_ok]
      apply exists_congr
      intro n
      apply exists_congr
      intro v
      rw [index_ok h _ _ _ _ _ rfl]
      rfl
    rw [eq]
    exact ⟨And.right,fun u => ⟨by obtain ⟨_,_,z,_⟩ := u; exact z.2.2.1,u⟩⟩
  have sub : M.sub A M.omega := fun i x => ((p i).mp x).1
  have start : M.mem M.empty A :=
    (a _).mpr ⟨_,_,Address.empty_start h,fun i b => False.elim (h.empty_spec _ b)⟩
  apply Path.branch_of_serial h sub sub (h.ne_empty start)
  intro x hx
  obtain ⟨n,v,b,r⟩ := (a _).mp hx
  obtain ⟨m,u,nm,nu,z,t⟩ := next h s w b.1 r
  obtain ⟨y,c⟩ := Address.index_total h nm nu
  exact ⟨y,(a _).mpr ⟨m,u,c,z⟩,(e _ _ _ _ _ _ b c).mpr t⟩
end Brief824.Approx
