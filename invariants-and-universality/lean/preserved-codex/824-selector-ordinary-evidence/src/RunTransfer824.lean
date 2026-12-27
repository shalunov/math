import OpenTable824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2100000
open IU16410
namespace Brief824.Run
open Indexed Oracle
universe u v
variable {N : Sets.{u}} {M : Sets.{v}} (j : Inner N M)
    {q : Program N} {k pc R B n b y m v W : N.obj}

def up (q : Program N) : Program M :=
  ⟨j.i q.len,j.i q.op,j.i q.reg,j.i q.yes,j.i q.no⟩

theorem program_up (p : program q) : program (up j q) :=
  ⟨(j.nat_iff _).mpr p.1,j.natmap p.2.1,j.natmap p.2.2.1,
    j.natmap p.2.2.2.1,j.natmap p.2.2.2.2⟩

theorem back {t : Program M} (p : program t) : ∃ q, program q ∧ up j q = t := by
  obtain ⟨l,nl,e⟩ := j.nat_back p.1
  obtain ⟨a,b',c,d⟩ := p.2
  rw [← e] at a b' c d
  obtain ⟨o,mo,eo⟩ := j.old_table nl a
  obtain ⟨r,mr,er⟩ := j.old_table nl b'
  obtain ⟨u,mu,eu⟩ := j.old_table nl c
  obtain ⟨v',mv,ev⟩ := j.old_table nl d
  refine ⟨⟨l,o,r,u,v'⟩,⟨nl,mo,mr,mu,mv⟩,?_⟩
  simp only [up,e,eo,er,eu,ev]

theorem safe_iff (p : program q) (mp : N.Map pc (N.succ k) N.omega)
    (mr : N.Map R (N.succ k) B)
    (a : trace N b y q.len q.op q.reg q.yes q.no n k pc R) :
    safe (up j q) (j.i k) (j.i pc) (j.i R) (j.i m) ↔ safe q k pc R m := by
  have one : ∀ i, N.mem i k →
      (M.mem (M.app (M.app (j.i R) (j.i i)) (M.app (j.i q.reg) (M.app (j.i pc) (j.i i)))) (j.i m) ↔
        N.mem (N.app (N.app R i) (N.app q.reg (N.app pc i))) m) := by
    intro i ik
    have s := (j.inside.succ_iff ..).mpr (.inr ik)
    have l := (a.2.2.2.2.1 _ ik).1
    rw [j.app mr s,j.app mp s,j.app p.2.2.1 l,j.app (a.1 _ s) (p.2.2.1.2 _ l).1,j.mem]
  constructor
  · exact fun v i ik => (one i ik).mp (v _ ((j.mem ..).mpr ik))
  · intro v x e
    obtain ⟨i,ik,rfl⟩ := j.unpack e
    exact (one i ik).mpr (v i ik)

theorem stopped_iff (p : program q) (rb : real N b) (ry : real N y) (nn : nat N n) :
    stopped (up j q) (j.i b) (j.i y) (j.i n) (j.i m) ↔ stopped q b y n m := by
  constructor
  · rintro ⟨t,c,S,U,nt,mc,ms,d,s⟩
    obtain ⟨h,nh,rfl⟩ := j.nat_back nt
    have hist := j.history nt ms
      (j.init (d.1 _ (j.outside.zero_le nt)) d.2.2.2.1) (fun i ih old =>
        j.after_step old (d.1 i ((j.outside.succ_iff ..).mpr (.inr ih)))
          (d.1 _ ((j.outside.step_le nt (j.outside.lt_nat nt ih)).mpr ih))
          (program_up j p).2.2.1 (d.2.2.2.2.1 i ih).1 (d.2.2.2.2.1 i ih).2)
    obtain ⟨R',rfl,e⟩ := hist
    rw [← j.succ] at mc e
    obtain ⟨pc',mp,rfl⟩ := j.old_table (j.inside.succ_nat nh) mc
    have mr := (j.map_iff ..).mp e
    have a := (trace_valid j rb ry p nn nh mp mr).mp d
    exact ⟨h,pc',R',vectors N,nh,mp,mr,a,(safe_iff j p mp mr a).mp s⟩
  · rintro ⟨t,c,S,U,nt,mc,ms,d,s⟩
    have a := j.natmap mc
    have e := (j.map_iff ..).mpr ms
    rw [j.succ] at a e
    exact ⟨_,_,_,_,(j.nat_iff _).mpr nt,a,e,(trace_valid j rb ry p nn nt mc ms).mpr d,
      (safe_iff j p mc ms d).mpr s⟩

theorem pattern_up (ry : real N y) (nm : nat N m) (a : pattern N W m v y) :
    pattern M (j.i W) (j.i m) (j.i v) (j.i y) := by
  intro i im
  obtain ⟨k,km,rfl⟩ := j.unpack im
  rw [j.at_pair,j.app ry (j.inside.lt_nat nm km),← j.one,j.eq_iff,a _ km]

theorem same_open (p : program q) (rb : real N b) (W : N.obj) :
    Layer.agrees j (openAt q b W) (openAt (up j q) (j.i b) (j.i W)) := by
  intro i k
  constructor
  · rintro ⟨m',v',d,y',ry,c,t⟩
    obtain ⟨a,na,rfl⟩ := j.nat_back d.1
    obtain ⟨u,_,rfl⟩ := j.nat_back d.2.1
    obtain ⟨x,rx,r⟩ := j.inside.characteristic (Syntax.cell 1 2 0) (push W fun _ => u)
    have g : pattern N W a u x := by
      intro l la
      rw [r l (j.inside.lt_nat na la),Syntax.cell_ok _ j.inside]
      rfl
    have z := shares j.outside d.1 ((j.real_iff _).mpr rx) ry (pattern_up j rx na g) c t
    exact ⟨a,u,(j.idx_iff a u k.val).mp d,x,rx,g,(stopped_iff j p rb rx i.property).mp z⟩
  · rintro ⟨a,u,d,x,rx,g,t⟩
    exact ⟨_,_,(j.idx_iff ..).mpr d,_,(j.real_iff _).mpr rx,pattern_up j rx d.1 g,
      (stopped_iff j p rb rx i.property).mpr t⟩
end Brief824.Run
