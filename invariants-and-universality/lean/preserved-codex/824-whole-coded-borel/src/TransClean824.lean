import TransOne824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
open IU16410
namespace Brief824.Degree
open Syntax Indexed Approx Run Relative
universe u
variable {M : Sets.{u}} (h : ZF M)

open Classical
variable {p q r : Program M} {A G z m i V : M.obj}

def resetPrefix (M : Sets.{u}) (f : M.obj → M.obj) (j W : M.obj) :=
  ∀ k, M.mem k j → M.app W (f k) = M.empty

include h
theorem clear_regs (v : router h p q r m) (u : closedRun r z G)
    (il : M.mem i p.len) (test : ¬ M.mem (M.app p.op i) M.two)
    (ma : regVec M A) (a : live M G (tagPc h 0 i M.empty) V)
    (d : tapeRep M (outReg h) M.omega A V) :
    ∃ W, live M G (tagPc h 1 i m) W ∧ tapeRep M (outReg h) M.omega A W ∧
      M.app W (scratchReg h) = M.empty ∧ resetPrefix M (inReg h) m W := by
  have line' := route_fixed h v il 0 (by decide)
  simp only [atMode,fetchNat,il,ite_true,test,ite_false] at line'
  obtain ⟨T,l,b,f⟩ := burn h u line' (tagNat h ..) (tagNat h ..) (pc_nat h ..) a
  have tp := tagMap h 1 (tm_const h (h.lt_nat v.left.1 il)) (tm_id h)
  obtain ⟨J,mj,wj⟩ := tp
  obtain ⟨F,mf,wf⟩ := reg_out h
  obtain ⟨L,ml,wl⟩ := reg_in h
  let s := push (M.succ m) (push J (push M.omega (push G (push F (push A
    (push (scratchReg h) (push M.empty fun _ => L)))))))
  let phi := Formula.imp (.mem 0 1) (Run.F.fetch 2 0 (someQ (both (liveF 5 6 1 0)
    (both (tapeRepF 7 5 8 0) (both (cell 0 9 10)
      (.all (.imp (.mem 0 3) (Run.F.fetch 12 0 (cell 2 0 12)))))))))
  have g : ∀ j, nat M j → M.mem j (M.succ m) → ∃ W, live M G (tagPc h 1 i j) W ∧
      tapeRep M (outReg h) M.omega A W ∧ M.app W (scratchReg h) = M.empty ∧
      resetPrefix M (inReg h) j W := by
    refine inductionNat h _ phi s ?_ ?_ ?_
    · intro j nj
      unfold phi
      rw [imp_ok,mem_ok]
      refine imp_congr_right fun r' => ?_
      simp only [Run.F.fetch,some_ok,both_ok,cell_ok _ h,push,s,h.cell_app mj nj,Run.F.exists_at,
        wj _ nj,all_ok,imp_ok,mem_ok]
      apply exists_congr
      intro W
      rw [live_ok h _ _ _ _ _ rfl]
      refine and_congr_right fun a' => ?_
      rw [tapeRep_ok h _ 7 5 8 0 (f := outReg h) mf wf (fun _ => id) ma a'.1]
      refine and_congr Iff.rfl (and_congr (h.cell_app a'.1 (pc_nat h ..) _) ?_)
      unfold resetPrefix
      apply forall_congr'
      intro k
      apply imp_congr_right
      intro kj
      have nk := h.lt_nat nj kj
      simp only [h.cell_app ml nk,Run.F.exists_at]
      rw [wl _ nk]
      exact h.cell_app a'.1 (pc_nat h ..) _
    · intro _
      exact ⟨T,l,fun _ nk => (f _ (pc_nat h ..) (tmp_out h nk)).trans (d _ nk),
        b,fun _ k => False.elim (h.empty_spec _ k)⟩
    intro j nj ih e'
    have jm := (h.step_le v.bound nj).mp e'
    have ja := (h.succ_iff ..).mpr (.inr jm)
    obtain ⟨W,t,w,s',g'⟩ := ih ja
    have z' := v.instructions 1 (by decide) i il _ (.inl ja)
    simp only [atMode,jm,ite_true] at z'
    obtain ⟨W',t',b',f'⟩ := burn h u z' (tagNat h ..) (tagNat h ..) (pc_nat h ..) t
    refine ⟨W',t',fun _ nk => (f' _ (pc_nat h ..) (bank_ne h nk nj)).trans (w _ nk),
      (f' _ (pc_nat h ..) (tmp_in h nj).symm).trans s',?_⟩
    intro k k'
    rcases (h.succ_iff ..).mp k' with rfl|y'
    · exact b'
    exact (f' _ (pc_nat h ..) (fun eq => h.no_loop _
      (in_inj h (h.lt_nat nj y') nj eq ▸ y' : M.mem j j))).trans (g' _ y')
  exact g _ v.bound ((h.succ_iff ..).mpr (.inl rfl))
end Brief824.Degree
