import Slices824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

variable {W b : M.obj}
theorem pattern_iff (d : Principal.dictionary M W) (c : Context M) (k : O M) :
    requiresAt (Word.positive h) (Word.negative h) (left c) k ↔
      ∃ m v, idx c.B m v (num c k).val ∧ pattern c.B (c.j.i W) m v c.x := by
  obtain ⟨n,w,rfl⟩ := decompose h k
  have f := (c.j.idx_iff ..).mpr (Indexed.index h n w)
  constructor
  · rintro ⟨p,q⟩
    refine ⟨_,_,f,?_⟩
    intro i t
    obtain ⟨a,r,rfl⟩ := c.j.unpack t
    let l : O M := ⟨a,h.lt_nat n.property r⟩
    rw [c.j.at_pair,d _ _ w.property l.property]
    exact ⟨fun m => p l ⟨n,w,rfl,r,m⟩,
      fun m => Classical.byContradiction fun u => q l ⟨n,w,rfl,r,u⟩ m⟩
  · rintro ⟨m,v,g,r⟩
    obtain ⟨rfl,rfl⟩ := Address.unique c.j.outside g f
    have t (i : O M) (a : M.mem i.val n.val) :
        Word.marked M w.val i.val ↔ left c i :=
      (d _ _ w.property i.property).symm.trans ((c.j.at_pair ..).symm.trans
        (r _ ((c.j.mem ..).mpr a)))
    constructor
    · rintro i ⟨j,l,e,a,b⟩
      obtain ⟨rfl,rfl⟩ := (pair_eq h).mp e
      exact (t i a).mp b
    · rintro i ⟨j,l,e,a,b⟩
      obtain ⟨rfl,rfl⟩ := (pair_eq h).mp e
      exact fun u => b ((t i a).mpr u)

def probe (W b : M.obj) (c : Context M) (i n : O M) :=
  ∃ q : Program M, Table.named W i.val q ∧ run (Run.up c.j q) (c.j.i b) c.x (num c n).val

theorem probe_code (d : Principal.dictionary M W) (rb : real M b) :
    coded (matrix h (probe W b)) := by
  refine split_index h (some_of h (requirements h (left_code h)
    (Word.pos_rel h) (Word.neg_rel h)) (Table.requests h W rb)) ?_
  intro c i n
  rw [mat_ok]
  have w := Approx.upward c.j (Principal.working h d)
  constructor
  · rintro ⟨k,⟨j,l,e,q,t,a⟩,v⟩
    obtain ⟨f,g⟩ := Address.unique h e (Indexed.index h i n)
    have ji : j = i := Subtype.ext f
    have ln : l = n := Subtype.ext g
    subst j l
    exact ⟨q,t,(local_iff c.j.outside (program_up c.j (Table.good t)) c.rx w (num c n)).mpr
      ⟨num c k,(same_open c.j (Table.good t) rb W n k).mpr a,(pattern_iff h d c k).mp v⟩⟩
  · rintro ⟨q,t,r⟩
    obtain ⟨k,a,v⟩ := (local_iff c.j.outside (program_up c.j (Table.good t)) c.rx w (num c n)).mp r
    obtain ⟨l,rfl⟩ := Bad.onto c.j k
    exact ⟨l,⟨i,n,Indexed.index h i n,q,t,(same_open c.j (Table.good t) rb W n l).mp a⟩,
      (pattern_iff h d c l).mpr v⟩
end Brief824.Degree
