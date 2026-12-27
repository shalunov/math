import TransMacro824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
open IU16410
namespace Brief824.Degree
open Syntax Indexed Approx Run Relative
universe u
variable {M : Sets.{u}} (h : ZF M)

open Classical
variable {p q r : Program M} {x y z m n : M.obj}
include h

theorem starts (rx : real M x) (a : ∀ i, nat M i → run p x y i) :
    M.mem M.empty p.len := by
  have nt : nat M M.two := h.succ_nat (h.succ_nat h.zero_nat)
  obtain ⟨k,P,R,_,nk,_,_,_,s,v,_,t,_,l⟩ := a _ nt
  rcases (h.succ_iff ..).mp (h.zero_le nk) with e|e
  · subst k
    have d := (rx.2 _ nt).1
    rw [← l,v] at d
    exact False.elim (h.no_loop _ d)
  rw [← s]
  exact (t _ e).1

/-- A simulation for a single input. A call to the second program starts
in a cleared bank whose bound contains every register it can inspect.
An arbitrary exit from that program is interpreted as a return. -/
theorem composed_run (v : router h p q r m) (rz : real M z)
    (first : M.mem M.empty p.len) (sub : ∀ k, nat M k → run q y z k)
    (nn : nat M n) (a : run p x y n) : run r x z n := by
  obtain ⟨G,u,⟨V,w,eq,zeros⟩,finish⟩ := run_domain h (x := x) v.ready rz nn
  obtain ⟨k,P,R,B,nk,mp,mr,rows,c,d,o,t,l,f⟩ := a
  have init : tapeRep M (outReg h) M.omega (M.app R M.empty) V := by
    intro i ni
    by_cases e : i = M.empty
    · subst i
      rw [outReg,pc_start h,eq,d]
    have ne : outReg h i ≠ M.empty :=
      fun p' => e (out_inj h ni h.zero_nat (p'.trans (pc_start h).symm))
    exact (zeros _ (pc_nat h ..) ne).trans (o i ni e).symm
  have label : mainPC h p r.len (M.app P M.empty) = M.empty := by
    simp only [mainPC,c,first,ite_true,tagPc,pc_start h]
    exact pc_start h
  have start : live M G (mainPC h p r.len (M.app P M.empty)) V := label.symm ▸ w
  have noReg (W) : tapeRep M (outReg h) M.empty V W :=
    fun _ e => False.elim (h.empty_spec _ e)
  have done : ∃ W, live M G (mainPC h p r.len (M.app P k)) W ∧
      tapeRep M (outReg h) M.omega (M.app R k) W ∧ tapeRep M (outReg h) M.empty V W := by
    refine follow h (reg_out h) (reg_out h) (main_term h v) (fun _ => id)
      (fun _ e => False.elim (h.empty_spec _ e)) w.1 nk mp mr rows ⟨V,start,init,noReg V⟩ ?_
    intro i T il a' t' _
    have step' := (h.step_le nk (h.lt_nat nk il)).mpr il
    obtain ⟨U,b,g⟩ := macro_step h v u sub (t i il).1 (mp.2 _ step').1
      (rows _ ((h.succ_iff ..).mpr (.inr il))) (rows _ step') (t i il).2 a' t'
    exact ⟨U,b,g,noReg _⟩
  obtain ⟨W,b,g,_⟩ := done
  simp only [mainPC,l,ite_false] at b
  refine finish _ _ b (h.no_loop _) ?_
  have out := g _ h.zero_nat
  rw [outReg,pc_start h] at out
  exact out.trans f

/-- Transitivity on the original internal oracle-register definition.
The supplied machine lengths, program counters, inputs, registers and all
times of both simulations range over the model's own omega. -/
theorem tle_trans (rx : real M x) (ry : real M y) (rz : real M z)
    (a : tle M x y) (b : tle M y z) : tle M x z := by
  obtain ⟨k,o,g,j,r,nk,mo,mg,mj,mr,s⟩ := a
  obtain ⟨l,O,G,J,R,nl,mO,mG,mJ,mR,t⟩ := b
  let p : Program M := ⟨k,o,g,j,r⟩
  let q : Program M := ⟨l,O,G,J,R⟩
  have a : program p := ⟨nk,mo,mg,mj,mr⟩
  have b : program q := ⟨nl,mO,mG,mJ,mR⟩
  obtain ⟨f,m,v⟩ := router_exists h a b
  have sub : ∀ i, nat M i → run q y z i := t
  have main : ∀ i, nat M i → run p x y i := s
  have first := starts h rx main
  have _second := starts h ry sub
  obtain ⟨l',o',g',j',r'⟩ := v.ready
  exact ⟨_,_,_,_,_,l',o',g',j',r',fun i ni => composed_run h v rz first sub ni (main i ni)⟩
end Brief824.Degree
