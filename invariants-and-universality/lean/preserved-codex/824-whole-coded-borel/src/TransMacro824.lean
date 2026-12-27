import TransSpread824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
open IU16410
namespace Brief824.Degree
open Syntax Indexed Approx Run Relative
universe u
variable {M : Sets.{u}} (h : ZF M)

open Classical
variable {p q r : Program M} {A G z m i V j B y : M.obj}
include h
theorem oracle_branch (v : router h p q r m) (u : closedRun r z G)
    (sub : ∀ n, nat M n → run q y z n)
    (il : M.mem i p.len) (ma : regVec M A)
    (d : tapeRep M (outReg h) M.omega A V)
    (a : live M G (tagPc h 0 i M.empty) V)
    (test : ¬ M.mem (M.app p.op i) M.two)
    (br : (M.app y (M.app A (M.app p.reg i)) = M.one ∧ j = M.app p.yes i) ∨
      (M.app y (M.app A (M.app p.reg i)) = M.empty ∧ j = M.app p.no i)) :
    ∃ W, live M G (mainPC h p r.len j) W ∧ tapeRep M (outReg h) M.omega A W := by
  obtain ⟨U,l,k,w,e⟩ := clear_regs h v u il test ma a d
  obtain ⟨T,t,g,f,b⟩ := copy_input h v u il l k w e
  have na := (ma.2 _ (v.left.2.2.1.2 i il).1).1
  obtain ⟨W,s,bit,w'⟩ := inner_call h v u il t g ma f b (sub _ na)
  have c := route_fixed h v il 7 (by decide)
  simp only [atMode,fetchNat,il,ite_true] at c
  rcases br with ⟨b',rfl⟩|⟨b',rfl⟩
  · have ny := term_nat (main_term h v) (v.left.2.2.2.1.2 i il).1
    obtain ⟨W',s',_,e'⟩ := dec_pos h u c ny (pc_nat h ..) s h.zero_nat (bit.trans b')
    exact ⟨W',s',fun j nj => (e' (outReg h j) (pc_nat h ..) (bank_ne h nj h.zero_nat)).trans (w' _ nj)⟩
  · have nn := term_nat (main_term h v) (v.left.2.2.2.2.2 i il).1
    exact ⟨W,dec_zero u c nn s (bit.trans b'),w'⟩

theorem macro_step (v : router h p q r m) (u : closedRun r z G)
    (sub : ∀ n, nat M n → run q y z n)
    (il : M.mem i p.len) (nj : nat M j) (ma : regVec M A) (mb : regVec M B)
    (st : step M y p.op p.reg p.yes p.no i A j B)
    (a : live M G (mainPC h p r.len i) V)
    (d : tapeRep M (outReg h) M.omega A V) :
    ∃ W, live M G (mainPC h p r.len j) W ∧ tapeRep M (outReg h) M.omega B W := by
  by_cases e : M.mem (M.app p.op i) M.two
  · have cmd := route_fixed h v il 0 (by decide)
    simp only [atMode,fetchNat,il,ite_true,e] at cmd
    have cmd' : line r (mainPC h p r.len i)
        ⟨M.app p.op i,outReg h (M.app p.reg i),mainPC h p r.len (M.app p.yes i),
          mainPC h p r.len (M.app p.no i)⟩ := by
      simp only [mainPC,il,ite_true] at cmd ⊢
      exact cmd
    obtain ⟨W,b,c,_⟩ := emulate_step h v.left u (main_term h v) (reg_out h)
      (fun _ _ => out_inj h) (fun _ => id) (reg_out h) (E := M.empty) (A := A)
      (fun _ t => False.elim (h.empty_spec _ t)) il nj (v.left.2.2.1.2 i il).1
      (fun _ t => False.elim (h.empty_spec _ t)) mb st cmd' (.inr e) a d
      (fun _ t => False.elim (h.empty_spec _ t))
    exact ⟨W,b,c⟩
  rcases st.2 with ⟨k,_⟩|⟨k,_⟩|⟨_,w,b⟩
  · exact False.elim (e (k.symm ▸ (show M.mem M.empty M.two from h.zero_le (h.succ_nat h.zero_nat))))
  · exact False.elim (e (k.symm ▸ (show M.mem M.one M.two from (h.succ_iff ..).mpr (.inl rfl))))
  have eq : B = A := by
    refine h.graph_ext mb ma ?_
    intro k nk
    by_cases b' : k = M.app p.reg i
    · subst k
      exact w
    exact st.1 k nk b'
  rw [eq]
  simp only [mainPC,il,ite_true] at a
  exact oracle_branch h v u sub il ma d a e b
end Brief824.Degree
