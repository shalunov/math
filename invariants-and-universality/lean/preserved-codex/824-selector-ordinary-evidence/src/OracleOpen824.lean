import LiftLayers824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2300000
open IU16410
namespace Brief824.Run
open Indexed Oracle Syntax
universe u v
variable {M : Sets.{u}} {N : Sets.{v}} (h : ZF M)
structure Program (M : Sets.{u}) where
  len : M.obj
  op : M.obj
  reg : M.obj
  yes : M.obj
  no : M.obj
def program (q : Program M) := tables M q.len q.op q.reg q.yes q.no

def pattern (M : Sets.{u}) (W m v y : M.obj) :=
  ∀ i, M.mem i m → (M.atPair W v i ↔ M.app y i = M.one)
def safe (q : Program M) (k pc R m : M.obj) :=
  ∀ i, M.mem i k → M.mem (M.app (M.app R i) (M.app q.reg (M.app pc i))) m

def run (q : Program M) (b y n : M.obj) :=
  ∃ k pc R B, nat M k ∧ M.Map pc (M.succ k) M.omega ∧ M.Map R (M.succ k) B ∧
    trace M b y q.len q.op q.reg q.yes q.no n k pc R

def stopped (q : Program M) (b y n m : M.obj) :=
  ∃ k pc R B, nat M k ∧ M.Map pc (M.succ k) M.omega ∧ M.Map R (M.succ k) B ∧
    trace M b y q.len q.op q.reg q.yes q.no n k pc R ∧ safe q k pc R m
def openAt (q : Program M) (b W : M.obj) (n w : O M) :=
  ∃ m v, idx M m v w.val ∧ ∃ y, real M y ∧ pattern M W m v y ∧ stopped q b y n.val m

variable {q : Program M} {b x y k n R pc m v W : M.obj}
include h
theorem bounded (p : program q) (nk : nat M k)
    {B : M.obj} (mp : M.Map pc (M.succ k) M.omega) (mr : M.Map R (M.succ k) B)
    (a : trace M b y q.len q.op q.reg q.yes q.no n k pc R) :
    ∃ m, nat M m ∧ safe q k pc R m := by
  let S := fun i j => ∃ l f r, M.atPair pc i l ∧ M.atPair R i f ∧
    M.atPair q.reg l r ∧ M.atPair f r j
  have t : RelIn M (fun i j => S i.val j.val) := by
    refine rel_by h _ (someQ (someQ (someQ (both (cell 6 4 2)
      (both (cell 7 4 1) (both (cell 8 2 0) (cell 1 0 3)))))))
      (push pc (push R fun _ => q.reg)) ?_
    intro i j z
    simp only [some_ok,both_ok,cell_ok _ h,push,S]
  obtain ⟨E,e⟩ := t
  -- Separate the actual pc and R entries to use uniqueness at each stage.
  obtain ⟨m,nm,d⟩ := Approx.uniform h E M.omega _ nk
  refine ⟨m,nm,?_⟩
  intro i u
  have ni := h.lt_nat nk u
  have ik := (h.succ_iff ..).mpr (.inr u)
  have il := (a.2.2.2.2.1 i u).1
  have nr := (p.2.2.1.2 _ il).1
  have nj := ((a.1 i ik).2 _ nr).1
  have w := (e ⟨i,ni⟩ ⟨_,nj⟩).mpr ⟨_,_,_,(mp.2 _ ik).2,(mr.2 _ ik).2,
    (p.2.2.1.2 _ il).2,((a.1 i ik).2 _ nr).2⟩
  obtain ⟨j,jm,ij,jw⟩ := d _ u ⟨_,nj,w,nj⟩
  obtain ⟨l,f,r,pl,rf,lr,rj⟩ := (e ⟨i,ni⟩ ⟨j,jw⟩).mp ij
  rw [← (h.fmap mp pl).2] at lr
  rw [← (h.fmap mr rf).2,← (h.fmap p.2.2.1 lr).2] at rj
  rw [(h.fmap (a.1 _ ik) rj).2]
  exact jm

theorem shares (nn : nat M m) (rx : real M x) (ry : real M y)
    (u : pattern M W m v x) (t : pattern M W m v y) (s : stopped q b y n m) :
    stopped q b x n m := by
  obtain ⟨k,pc,R,B,nk,mp,mr,a,g⟩ := s
  refine ⟨k,pc,R,B,nk,mp,mr,⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,?_,a.2.2.2.2.2⟩,g⟩
  intro i ik
  have jm := g i ik
  have nj := h.lt_nat nn jm
  have same := h.bit_present (rx.2 _ nj).1 (ry.2 _ nj).1 ((u _ jm).symm.trans (t _ jm))
  obtain ⟨l,e⟩ := a.2.2.2.2.1 _ ik
  refine ⟨l,?_⟩
  unfold step
  simp only [same]
  exact e

theorem local_iff (p : program q) (rx : real M x) (w : Approx.works M W) (i : O M) :
    run q b x i.val ↔ ∃ a : O M, openAt q b W i a ∧
      ∃ m v, idx M m v a.val ∧ pattern M W m v x := by
  constructor
  · rintro ⟨k,pc,R,B,nk,mp,mr,t⟩
    obtain ⟨m,nm,g⟩ := bounded h p nk mp mr t
    obtain ⟨A,e⟩ := h.separation (cell 1 0 2) (push x fun _ => M.one) m
    obtain ⟨v,nv,d⟩ := Approx.select h w A _ nm
    have c : pattern M W m v x := by
      intro j jm
      have nj := h.lt_nat nm jm
      rw [d j nj,e,cell_ok _ h]
      simp only [push,jm,true_and,h.cell_app rx nj]
    obtain ⟨z,r⟩ := Address.index_total h nm nv
    exact ⟨⟨z,r.2.2.1⟩,⟨m,v,r,x,rx,c,k,pc,R,B,nk,mp,mr,t,g⟩,m,v,r,c⟩
  · rintro ⟨_,⟨m,v,c,y,ry,t,s⟩,l,u,d,a⟩
    obtain ⟨rfl,rfl⟩ := Address.unique h c d
    obtain ⟨k,pc,R,B,nk,mp,mr,e,_⟩ := shares h c.1 rx ry a t s
    exact ⟨k,pc,R,B,nk,mp,mr,e⟩
end Brief824.Run
