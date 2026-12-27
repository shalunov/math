import Match824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1900000
open IU16410
namespace Brief824.Principal
open Indexed UnionCode Table Run
universe u
variable {M : Sets.{u}} (h : ZF M) {W y x b c : M.obj}

theorem depends {q : Program M} {n : M.obj} (e : M.app b n = M.app c n) :
    run q b x n ↔ run q c x n := by
  simp only [run,Oracle.trace,e]

theorem bit (d : dictionary M W) (rx : real M x) (ry : real M y)
    (rb : real M b) (rc : real M c) (i n : O M) (bz : ¬onBit M b n) (co : onBit M c n) :
    ((matchesAt h W b x i n ∧ ¬onBit M y n) ∨ (matchesAt h W c x i n ∧ onBit M y n)) ↔
      ∃ q : Program M, named W i.val q ∧ run q y x n.val := by
  rw [matches_iff h d rx,matches_iff h d rx]
  by_cases e : onBit M y n
  · have u := h.bit_present (rc.2 _ n.property).1 (ry.2 _ n.property).1 (iff_of_true co e)
    simp only [e,not_true_eq_false,and_false,false_or,and_true,depends u]
  · have u := h.bit_present (rb.2 _ n.property).1 (ry.2 _ n.property).1 (iff_of_false bz e)
    simp only [e,not_false_eq_true,and_false,or_false,and_true,depends u]

theorem program_test {f : M.obj} (mf : Word.allBasic h f) (d : dictionary M W) :
    ∃ q, code M q ∧ ∀ x y, real M x → real M y → ∀ i n,
      (eval M q x y (pair h i n).val ↔
        ∃ t : Program M, named W i.val t ∧ run t y (M.app f x) n.val) := by
  obtain ⟨p,rp,u⟩ := h.characteristic (.bot) (fun _ => M.empty)
  obtain ⟨r,rr,v⟩ := h.characteristic (.eq 0 0) (fun _ => M.empty)
  obtain ⟨q,cq,e⟩ := matches_code h mf W rp rr
  refine ⟨q,cq,?_⟩
  intro x y rx ry i n
  exact (e _ _ rx ry i n).trans (bit h d (Word.image mf.1 rx) ry rp rr i n
    (fun eq => (u _ n.property).mp eq) ((v _ n.property).mpr rfl))

theorem per_program {f : M.obj} (mf : Word.allBasic h f) (d : dictionary M W) :
    ∃ q, code M q ∧ ∀ x y, real M x → real M y → ∀ i : O M,
      (eval M q x y i.val ↔
        ∃ t : Program M, named W i.val t ∧ ∀ n, nat M n → run t y (M.app f x) n) := by
  obtain ⟨p,cp,e⟩ := program_test h mf d
  have nil : RelIn M (fun _ _ => False) := ⟨M.empty,fun _ _ =>
    ⟨fun z => h.empty_spec _ z,False.elim⟩⟩
  obtain ⟨q,cq,a⟩ := conjunction h cp (Indexed.flip h (fst_in h)) nil
  refine ⟨q,cq,?_⟩
  intro x y rx ry i
  rw [a x y rx ry]
  constructor
  · intro v
    obtain ⟨t,b,_⟩ := (e _ _ rx ry i (zero h)).mp (v.1 _ ⟨_,rfl⟩)
    refine ⟨t,b,?_⟩
    intro n nn
    obtain ⟨l,c,w⟩ := (e _ _ rx ry i ⟨n,nn⟩).mp (v.1 _ ⟨_,rfl⟩)
    rw [rigid h b c]
    exact w
  · rintro ⟨t,b,v⟩
    refine ⟨?_,fun _ => False.elim⟩
    rintro _ ⟨n,rfl⟩
    exact (e _ _ rx ry i n).mpr ⟨t,b,v _ n.property⟩
end Brief824.Principal
