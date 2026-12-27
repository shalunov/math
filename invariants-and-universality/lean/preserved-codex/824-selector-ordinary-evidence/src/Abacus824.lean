import AbacusMove824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
open IU16410
namespace Brief824.Abacus
universe u v
variable {M : Sets.{u}} {N : Sets.{v}}

/-- A unary tally machine with a finite list of Gödel-numbered instructions.
The transition changes a single tally mark, or reads a bit addressed by
the first blank on the selected track. Leaving the list halts the run. -/
def run (M : Sets.{u}) (y l program n bit : M.obj) :=
  ∃ t pc T, nat M t ∧ M.Map pc (M.succ t) M.omega ∧ M.Map T (M.succ t) (vectors M) ∧
    (∀ i, M.mem i (M.succ t) → store M (M.app T i)) ∧
    M.app pc M.empty = M.empty ∧
    (∀ k, nat M k → ∀ b, nat M b → (M.atPair (M.app T M.empty) k b ↔ k = M.empty ∧ M.mem b n)) ∧
    (∀ i, M.mem i t → M.mem (M.app pc i) l ∧ move M y program (M.app pc i) (M.app T i)
      (M.app pc (M.succ i)) (M.app T (M.succ i))) ∧
    ¬ M.mem (M.app pc t) l ∧ blank M (M.app T t) M.empty bit

def computes (M : Sets.{u}) (x y : M.obj) :=
  ∃ l p, nat M l ∧ M.Map p l M.omega ∧ ∀ n, nat M n → run M y l p n (M.app x n)

variable (h : ZF M)
include h
theorem start {n D f : M.obj} (nn : nat M n) (d : mirrors M D f) :
    (∀ k, nat M k → ∀ b, nat M b → (M.atPair D k b ↔ k = M.empty ∧ M.mem b n)) ↔
    M.app f M.empty = n ∧ (∀ k, nat M k → k ≠ M.empty → M.app f k = M.empty) := by
  constructor
  · intro e
    refine ⟨same_height h (d _ h.zero_nat) ⟨nn,?_⟩,?_⟩
    · intro b nb
      rw [e _ h.zero_nat _ nb]
      exact and_iff_right rfl
    · intro k nk ne
      apply (empty_iff h (d _ nk)).mp
      exact fun e' => ne (((e _ nk _ h.zero_nat).mp e').1)
  · rintro ⟨u,v⟩ k nk b nb
    rw [(d _ nk).2 _ nb]
    by_cases e : k = M.empty
    · rw [e,u]
      exact (and_iff_right rfl).symm
    · rw [v _ nk e]
      exact ⟨fun p => False.elim (h.empty_spec _ p),fun p => False.elim (e p.1)⟩

theorem run_iff {x y l p op reg yes no n : M.obj} (hy : real M y)
    (t : Oracle.tables M l op reg yes no) (c : compiles M l p op reg yes no) (nn : nat M n) :
    run M y l p n (M.app x n) ↔ ∃ k pc R B, nat M k ∧ M.Map pc (M.succ k) M.omega ∧
      M.Map R (M.succ k) B ∧ Oracle.trace M x y l op reg yes no n k pc R := by
  constructor
  · rintro ⟨k,pc,T,nk,m,mt,rows,pc0,init,seq,halt,bit⟩
    obtain ⟨R,mr,u⟩ := read_all h mt rows
    obtain ⟨in0,rest⟩ := (start h nn (u _ (h.zero_le nk)).2).mp init
    refine ⟨k,pc,R,_,nk,m,mr,(fun i hi => (u i hi).1),pc0,in0,rest,?_,halt,?_⟩
    · intro i hi
      obtain ⟨il,st⟩ := seq _ hi
      have ik := (h.succ_iff ..).mpr (.inr hi)
      have si := (h.step_le nk (h.lt_nat nk hi)).mpr hi
      exact ⟨il,(step_iff h hy t c il (u _ ik).2 (u _ si).2).mp st⟩
    · exact ((blank_iff h ((u _ ((h.succ_iff k k).mpr (.inl rfl))).2 _ h.zero_nat) _).mp bit).symm
  · rintro ⟨k,pc,R,B,nk,m,mr,rows,pc0,in0,rest,seq,halt,bit⟩
    obtain ⟨T,mt,u⟩ := write_all h mr rows
    refine ⟨k,pc,T,nk,m,mt,(fun i hi => all_mirrors (u i hi).1 (u i hi).2),pc0,
      (start h nn (u _ (h.zero_le nk)).2).mpr ⟨in0,rest⟩,?_,halt,?_⟩
    · intro i hi
      obtain ⟨il,st⟩ := seq _ hi
      have ik := (h.succ_iff ..).mpr (.inr hi)
      have si := (h.step_le nk (h.lt_nat nk hi)).mpr hi
      exact ⟨il,(step_iff h hy t c il (u _ ik).2 (u _ si).2).mpr st⟩
    · exact (blank_iff h ((u _ ((h.succ_iff k k).mpr (.inl rfl))).2 _ h.zero_nat) _).mpr bit.symm

theorem computes_iff {x y : M.obj} (hy : real M y) : computes M x y ↔ tle M x y := by
  constructor
  · rintro ⟨l,p,nl,mp,u⟩
    obtain ⟨op,reg,yes,no,t,c⟩ := disassemble h nl mp
    exact ⟨l,op,reg,yes,no,t.1,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2,
      fun n nn => (run_iff h hy t c nn).mp (u n nn)⟩
  · rintro ⟨l,op,reg,yes,no,nl,mo,mr,my,mn,u⟩
    have t : Oracle.tables M l op reg yes no := ⟨nl,mo,mr,my,mn⟩
    obtain ⟨p,mp,c⟩ := assemble h t
    exact ⟨l,p,nl,mp,fun n nn => (run_iff h hy t c nn).mpr (u n nn)⟩

omit h in
theorem absolute (j : Inner N M) {x y : N.obj} (hx : real N x) (hy : real N y) :
    computes M (j.i x) (j.i y) ↔ computes N x y := by
  rw [computes_iff j.outside ((j.real_iff y).mpr hy),computes_iff j.inside hy]
  exact (internal_transfer j).2.1 x y hx hy
end Brief824.Abacus
