import Double824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
open IU16410
namespace Brief824.Run
open Indexed Approx
universe u v
variable {N : Sets.{u}} {M : Sets.{v}} (j : Inner N M)
    {q t : Program N} {p b c r : N.obj}

theorem joint_projection (pq : program q) (pt : program t) (cp : code N p)
    (rb : real N b) (rc : real N c) (rr : real N r) :
    ∃ a, real N a ∧
      ((∃ x, Tree.projection N a x) ↔ joint q t b c p r) ∧
      ((∃ x, Tree.projection M (j.i a) x) ↔
        joint (up j q) (up j t) (j.i b) (j.i c) (j.i p) (j.i r)) ∧
      certificate j (¬ joint q t b c p r) a := by
  obtain ⟨D,e⟩ := Bad.system j.inside cp.1 rr false true
  obtain ⟨W,w⟩ := dictionary j.inside
  have abs : Layer.agrees j (simultaneous q t b c W)
      (simultaneous (up j q) (up j t) (j.i b) (j.i c) (j.i W)) :=
    fun i k => and_congr (same_open j pq rb W i k) (same_open j pt rc W i k)
  obtain ⟨a,ra,x,y,z⟩ := Layer.projection j D (joint_in j.inside pq pt rb rc W)
    (wires j.inside W true) (wires j.inside W false) abs
    (same_wires j W true) (same_wires j W false)
  have i := joint_solution (b := b) (c := c) j.inside pq pt w e cp rr
  have o := joint_solution (b := j.i b) (c := j.i c) j.outside (program_up j pq)
    (program_up j pt) (upward j w) (Bad.raised j cp.1 rr e)
    (((internal_transfer j).2.2.2.1 p).mpr cp) ((j.real_iff _).mpr rr)
  exact ⟨a,ra,x.trans i,y.trans o,fun no => z (fun s => no (i.mp s))⟩

theorem descend_upper (cp : code N p) (rb : real N b) (rc : real N c) (rr : real N r)
    (outer : ∃ x, real M x ∧ I M (j.i p) x (j.i r) ∧ tle M (j.i b) x ∧ tle M (j.i c) x) :
    ∃ x, real N x ∧ I N p x r ∧ tle N b x ∧ tle N c x := by
  obtain ⟨x,rx,i,⟨l,o,g,a,d,nl,mo,mg,ma,md,f⟩,⟨k,u,v,y,z,nk,mu,mv,my,mz,h⟩⟩ := outer
  let A : Program M := ⟨l,o,g,a,d⟩
  let B : Program M := ⟨k,u,v,y,z⟩
  obtain ⟨s,ps,sa⟩ := back j (t := A) ⟨nl,mo,mg,ma,md⟩
  obtain ⟨t,pt,tb⟩ := back j (t := B) ⟨nk,mu,mv,my,mz⟩
  obtain ⟨p',rp',e,r,_⟩ := joint_projection j ps pt cp rb rc rr
  rw [sa,tb] at r
  have yes := r.mpr ⟨x,rx,i,f,h⟩
  have v' := e.mp (Classical.byContradiction fun n => ((internal_transfer j).2.2.1 p' rp').1.mpr n yes)
  obtain ⟨w,rw',iw,sw,tw⟩ := v'
  exact ⟨w,rw',iw,⟨s.len,s.op,s.reg,s.yes,s.no,ps.1,ps.2.1,ps.2.2.1,ps.2.2.2.1,ps.2.2.2.2,sw⟩,
    ⟨t.len,t.op,t.reg,t.yes,t.no,pt.1,pt.2.1,pt.2.2.1,pt.2.2.2.1,pt.2.2.2.2,tw⟩⟩
end Brief824.Run
