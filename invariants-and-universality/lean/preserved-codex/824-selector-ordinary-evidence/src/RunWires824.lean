import RunTransfer824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
open IU16410
namespace Brief824.Run
open Indexed Syntax UnionCode
universe u v
variable {M : Sets.{u}} {N : Sets.{v}} (h : ZF M) {W : M.obj}
def literal (W : M.obj) (a : Bool) (w i : O M) :=
  ∃ n v : O M, w = pair h n v ∧ M.mem i.val n.val ∧ (Arc M W v i ↔ a = true)
def wire (W : M.obj) (a : Bool) (w j : O M) :=
  ∃ i, j = pair h (zero h) i ∧ literal h W a w i

theorem literals (W : M.obj) (a : Bool) : RelIn M (literal h W a) := by
  let A := fun x y => (Arc M W x y ↔ a = true)
  have r : RelIn M A := by
    cases a
    · refine rel_by h _ (neg (cell 3 1 0)) (fun _ => W) ?_
      intro x y t
      rw [neg_ok,cell_ok _ h]
      exact ⟨fun e => iff_of_false e Bool.false_ne_true,fun e t => Bool.false_ne_true (e.mp t)⟩
    · exact ⟨W,fun _ _ => ⟨fun b => iff_of_true b rfl,fun b => b.mpr rfl⟩⟩
  obtain ⟨E,e⟩ := r
  let q := someQ (someQ (both (Syntax.index 5 1 0 3) (both (.mem 2 1) (cell 6 0 2))))
  refine rel_by h _ q (push M.omega fun _ => E) ?_
  intro x y t
  unfold q
  rw [some_ok]
  constructor
  · rintro ⟨n,z⟩
    obtain ⟨v,z⟩ := (some_ok ..).mp z
    rw [both_ok,index_ok h _ _ _ _ _ rfl,both_ok,mem_ok,cell_ok _ h] at z
    let i : O M := ⟨n,z.1.1⟩
    let k : O M := ⟨v,z.1.2.1⟩
    exact ⟨i,k,Subtype.ext (Address.index_unique h z.1 (Indexed.index h i k)),
      z.2.1,(e k y).mp z.2.2⟩
  · rintro ⟨i,k,rfl,m,b⟩
    refine ⟨i.val,(some_ok ..).mpr ⟨k.val,?_⟩⟩
    rw [both_ok,index_ok h _ _ _ _ _ rfl,both_ok,mem_ok,cell_ok _ h]
    exact ⟨Indexed.index h i k,m,(e k y).mpr b⟩

theorem wires (W : M.obj) (a : Bool) : RelIn M (wire h W a) :=
  Indexed.flip h (tag h (zero h) (Indexed.flip h (literals h W a)))

theorem same_wires (j : Inner N M) (W : N.obj) (a : Bool) :
    Layer.agrees j (wire j.inside W a) (wire j.outside (j.i W) a) := by
  intro w i
  constructor
  · rintro ⟨x,e,k,l,t,m,b⟩
    obtain ⟨r,rfl⟩ := Bad.onto j x
    obtain ⟨n,rfl⟩ := Bad.onto j k
    obtain ⟨v,rfl⟩ := Bad.onto j l
    rw [(Bad.starts j).1,Bad.address,Bad.same_number] at e
    rw [Bad.address,Bad.same_number] at t
    exact ⟨r,e,n,v,t,(j.mem ..).mp m,(j.at_pair W v.val r.val).symm.trans b⟩
  · rintro ⟨r,e,n,v,t,m,b⟩
    refine ⟨Bad.up j r,?_,Bad.up j n,Bad.up j v,?_,(j.mem ..).mpr m,(j.at_pair ..).trans b⟩
    · rw [(Bad.starts j).1,Bad.address,Bad.same_number,e]
    · rw [Bad.address,Bad.same_number,t]

theorem applies {V x : M.obj}
    (a : ∀ i, Holds M V (pair h (zero h) i) ↔ onBit M x i) (w : O M) :
    requiresAt (wire h W true) (wire h W false) (Holds M V) w ↔
    ∃ n v, idx M n v w.val ∧ pattern M W n v x := by
  constructor
  · intro r
    obtain ⟨n,v,rfl⟩ := decompose h w
    refine ⟨_,_,Indexed.index h n v,?_⟩
    intro i im
    let l : O M := ⟨_,h.lt_nat n.property im⟩
    constructor
    · exact fun b => (a l).mp (r.1 _ ⟨l,rfl,n,v,rfl,im,iff_of_true b rfl⟩)
    · intro t
      exact Classical.byContradiction fun b =>
        r.2 _ ⟨l,rfl,n,v,rfl,im,iff_of_false b Bool.false_ne_true⟩ ((a l).mpr t)
  · rintro ⟨n,v,z,p⟩
    have e := fun (r s : O M) (u : w = pair h r s) => Address.unique h z
      (show idx M r.val s.val w.val from u.symm ▸ Indexed.index h r s)
    constructor
    · rintro _ ⟨k,rfl,r,s,u,m,b⟩
      obtain ⟨rfl,rfl⟩ := e r s u
      exact (a k).mpr ((p _ m).mp (b.mpr rfl))
    · rintro _ ⟨k,rfl,r,s,u,m,b⟩ t
      obtain ⟨rfl,rfl⟩ := e r s u
      exact Bool.false_ne_true (b.mp ((p _ m).mpr ((a k).mp t)))

theorem covers {q : Program M} {b x V : M.obj} (p : program q) (rx : real M x)
    (w : Approx.works M W) (a : ∀ i, Holds M V (pair h (zero h) i) ↔ onBit M x i) :
    Layer.cover (openAt q b W) (wire h W true) (wire h W false) (Holds M V) ↔
    ∀ n, nat M n → run q b x n := by
  constructor
  · intro t n nn
    obtain ⟨i,u,g⟩ := t ⟨n,nn⟩
    exact (local_iff h p rx w ⟨n,nn⟩).mpr ⟨i,u,(applies h a i).mp g⟩
  · intro t n
    obtain ⟨i,u,g⟩ := (local_iff h p rx w n).mp (t n.val n.property)
    exact ⟨i,u,(applies h a i).mpr g⟩
end Brief824.Run
