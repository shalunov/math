import IU891RegisterMatch

/-! Iteration along the supplied internal graph, including nonstandard
    lengths. The induction predicate is definable with the coded run. -/
open IU823FO Classical InvariantsUniversality
open InvariantsUniversality.Internal884 (edge op_spec CodeAt MapOn Change)
open IU891.Cover
noncomputable section
namespace IU891.Simulation
universe u
attribute [local instance] IU891.ReverseZF.structureOf IU891.ReverseZF.zf
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {M : Model.{u}}

variable {f p r : M.obj} {j k len st code input b : N M} {oracle : Real M}

def AtTime (code : N M) (f : M.obj) (j st : N M) :=
  ∃ r, M.mem (M.ordered j.v (M.ordered (lo st).v r)) f ∧ Tracks code st r

theorem run_inside (code : N M) (oracle : Real M) (input : N M) :
    Inside (run code oracle input) := by
  have d := (run_comp code oracle).ap ((Computes.kon input).pair Computes.ident)
  exact (d.cong (b:=run code oracle input) (by intro i; rw [lo_cp,hi_cp])).1

theorem time_def (k code : N M) (f : M.obj) {a : Fn M} (h : Inside a) :
    D (base M) (fun x => asN M x ≤ k → AtTime code f (asN M x) (a (asN M x))) := by
  obtain ⟨g,rfl⟩ := h.repr
  unfold AtTime Tracks
  fw

def Transitions (M : Model.{u}) (p x f : M.obj) (k : N M) :=
  ∀ m n c d, M.mem m k.v → Internal884.IsSucc m n → edge f m c → edge f n d →
    Internal884.Step p x c d

theorem time_step (g : Internal884.Graph p len.v Internal884.Instruction)
    (tr : Internal884.Graph f (S k).v Internal884.Config)
    (steps : Transitions M p oracle.v f k) (e : j < k)
    (atj : AtTime (binary M p len) f j st) :
    halt (binary M p len) st ≠ 0 ∧
      AtTime (binary M p len) f (S j) (advance (binary M p len) oracle st) := by
  obtain ⟨r,hj,t⟩ := atj
  have em := edge_mem.mpr hj
  obtain ⟨_,l,s,_,ms,eq⟩ := tr.typed em
  obtain ⟨_,rfl⟩ := op_inj (M:=M) (op_spec.mp eq)
  obtain ⟨d,hd⟩ := tr.2.1 (S j).v (ltS.mpr (Sle.mpr e))
  obtain ⟨_,l',s',_,_,ed⟩ := tr.typed hd
  rw [op_spec.mp ed] at hd
  have step := steps _ _ _ _ e (ReverseZF.succ_spec M j.v) em hd
  obtain ⟨ne,el,h⟩ := advance_spec (l:=l') (s:=s') g ms t step
  refine ⟨ne,s',?_,h⟩
  rw [el]
  exact edge_mem.mp hd

def first (code : N M) (oracle : Real M) (input k : N M) :=
  Machine.Smallest (fun j => halt code (run code oracle input j) = 0) k

theorem trace_sim (g : Internal884.Graph p len.v Internal884.Instruction)
    (hb : b = 0 ∨ b = 1) (h : Internal884.Runs p oracle.v input.v b.v) :
    ∃ k, first (binary M p len) oracle input k ∧
      tag (binary M p len) (run (binary M p len) oracle input k) = b := by
  obtain ⟨k₀,j,f,hk,hj,tr,⟨c,r,hc,ec,er,ez⟩,steps,⟨d,l,s,i,y,n,hd,ed,ep⟩⟩ := h
  let k : N M := ⟨k₀,hk⟩
  let code := binary M p len
  have tr' : Internal884.Graph f (S k).v Internal884.Config := by
    rw [(ReverseZF.succ_iff M _ _).mp hj] at tr
    exact tr
  have tracks (m : N M) : m ≤ k → AtTime code f m (run code oracle input m) := by
    apply D.ind (r:=fun t => t ≤ k → AtTime code f t (run code oracle input t))
      (time_def k code f (run_inside _ _ _)) _ _ m
    · intro _
      rw [run_zero]
      refine ⟨r,?_,tracks_initial code er ez⟩
      rw [initial,lo_cp]
      rw [op_spec.mp ec] at hc
      exact edge_mem.mp hc
    · intro t ih et
      have ht := Sle.mp et
      rw [run_succ]
      exact (time_step (oracle:=oracle) g tr' steps ht (ih (le_of_lt ht))).2
  have before (m : N M) (hm : m < k) : halt code (run code oracle input m) ≠ 0 :=
    (time_step (oracle:=oracle) g tr' steps hm (tracks m (le_of_lt hm))).1
  obtain ⟨u,hu,_⟩ := tracks k (refl _)
  rw [op_spec.mp ed] at hd
  have el := (op_inj (M:=M) (tr'.2.2 _ _ _ hd (edge_mem.mpr hu))).1
  rw [el] at ep
  obtain ⟨v,a,y',n',e,_,_,_,hl,_,eq⟩ := fetch_spec (l:=lo (run code oracle input k)) g ep
  have ht : tag code (run code oracle input k) = b := by
    unfold tag
    rw [eq,lo_cp]
    exact (N.ext e).symm
  refine ⟨k,⟨?_,before⟩,ht⟩
  change halt code (run code oracle input k) = 0
  rw [halt,ite_eq_left hl,ht]
  rcases hb with rfl|rfl <;> simp

end IU891.Simulation
