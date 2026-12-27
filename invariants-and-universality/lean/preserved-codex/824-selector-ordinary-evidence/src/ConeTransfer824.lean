import ConeGraph824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
open IU16410
namespace Brief824.Run
open Indexed
universe u v
variable {M : Sets.{u}} {N : Sets.{v}}

def hit (M : Sets.{u}) (b p r : M.obj) (d sign : Bool) :=
  ∃ x, real M x ∧ tle M b x ∧ (I M p x (Bad.input M d x r) ↔ sign = true)

theorem hit_iff (b p r : M.obj) (d sign : Bool) :
    hit M b p r d sign ↔ ∃ q : Program M, program q ∧ witness q b p r d sign := by
  constructor
  · rintro ⟨x,rx,⟨l,o,g,a,c,nl,mo,mg,ma,mc,f⟩,t⟩
    exact ⟨⟨l,o,g,a,c⟩,⟨nl,mo,mg,ma,mc⟩,x,rx,t,f⟩
  · rintro ⟨q,⟨nl,mo,mg,ma,mc⟩,x,rx,t,f⟩
    exact ⟨x,rx,⟨q.len,q.op,q.reg,q.yes,q.no,nl,mo,mg,ma,mc,f⟩,t⟩

variable (j : Inner N M) {p b r : N.obj}

/-- The disjunction is over the actual, possibly nonstandard, programs.
Every program in the outer structure descends to a program in the inner one. -/
theorem no_hit (cp : code N p) (rb : real N b) (rr : real N r) (d sign : Bool) :
    (¬ hit M (j.i b) (j.i p) (j.i r) d sign) ↔ ¬ hit N b p r d sign := by
  rw [hit_iff,hit_iff]
  constructor
  · rintro no ⟨q,pq,e⟩
    exact (same_program j pq cp rb rr d sign).mp
      (fun t => no ⟨up j q,program_up j pq,t⟩) e
  · rintro no ⟨s,ps,e⟩
    obtain ⟨q,pq,rfl⟩ := back j ps
    exact (same_program j pq cp rb rr d sign).mpr (fun t => no ⟨q,pq,t⟩) e

theorem universal (b p r : M.obj) (d : Bool) :
    (¬ hit M b p r d false) ↔
    ∀ x, real M x → tle M b x → I M p x (Bad.input M d x r) := by
  constructor
  · intro no x rx bx
    exact Classical.byContradiction fun z => no ⟨x,rx,bx,iff_of_false z Bool.false_ne_true⟩
  · exact fun f ⟨x,rx,bx,e⟩ => Bool.false_ne_true (e.mp (f x rx bx))

theorem diagonal_cone (cp : code N p) (rb : real N b) :
    (∀ x, real M x → tle M (j.i b) x → I M (j.i p) x x) ↔
      ∀ x, real N x → tle N b x → I N p x x :=
  (universal (j.i b) (j.i p) (j.i p) true).symm.trans
    ((no_hit j cp rb cp.1 true false).trans (universal b p p true))

theorem section_cone (cp : code N p) (rb : real N b) (rr : real N r) :
    (∀ x, real M x → tle M (j.i b) x → I M (j.i p) x (j.i r)) ↔
      ∀ x, real N x → tle N b x → I N p x r :=
  (universal (j.i b) (j.i p) (j.i r) false).symm.trans
    ((no_hit j cp rb rr false false).trans (universal b p r false))

theorem negative_cone (cp : code N p) (rb : real N b) (rr : real N r) :
    (∀ x, real M x → tle M (j.i b) x → ¬ I M (j.i p) x (j.i r)) ↔
      ∀ x, real N x → tle N b x → ¬ I N p x r := by
  have eq : ∀ (A : Sets.{v}) (a c s : A.obj), (¬ hit A a c s false true) ↔
      ∀ x, real A x → tle A a x → ¬ I A c x s :=
    fun _ _ _ _ => ⟨fun n x rx ax i => n ⟨x,rx,ax,iff_of_true i rfl⟩,
      fun f ⟨x,rx,ax,t⟩ => f _ rx ax (t.mpr rfl)⟩
  rw [← eq N,← no_hit j cp rb rr]
  exact ⟨fun f ⟨x,rx,ax,t⟩ => f _ rx ax (t.mpr rfl),
    fun n x rx ax i => n ⟨x,rx,ax,iff_of_true i rfl⟩⟩

theorem upward_diagonal (cp : code N p) :
    cone N (fun x => I N p x x) → cone M (fun x => I M (j.i p) x x) := by
  rintro ⟨a,ra,t⟩
  exact ⟨j.i a,(j.real_iff _).mpr ra,(diagonal_cone j cp ra).mpr t⟩
end Brief824.Run
