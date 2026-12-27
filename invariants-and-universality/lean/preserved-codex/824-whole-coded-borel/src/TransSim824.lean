import TransLoops824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
open IU16410
namespace Brief824.Degree
open Syntax Indexed Approx Run Relative
universe u
variable {M : Sets.{u}} (h : ZF M)

open Classical
def tapeRep (M : Sets.{u}) (f : M.obj → M.obj) (D U V : M.obj) :=
  ∀ i, M.mem i D → M.app V (f i) = M.app U i
def tapeRepF (F D U V : Nat) := Formula.all (.imp (.mem 0 (D+1))
    (Run.F.fetch (F+1) 0 (Run.F.fetch (U+2) 1 (cell (V+3) 1 0))))

variable {f g pc : M.obj → M.obj} {r p : Program M}
variable {D E A G x y z n k P R B U V : M.obj}

include h
theorem tapeRep_ok (s : Nat → M.obj) (a b c d : Nat)
    (m : regVec M (s a)) (e : ∀ i, nat M i → M.app (s a) i = f i)
    (u : M.sub (s b) M.omega) (w : regVec M (s c)) (v : regVec M (s d)) :
    (tapeRepF a b c d).holds M.mem s ↔ tapeRep M f (s b) (s c) (s d) := by
  rw [tapeRepF,all_ok]
  apply forall_congr'
  intro i
  rw [imp_ok,mem_ok]
  apply imp_congr_right
  intro t
  change M.mem i (s b) at t
  have ni := u _ t
  simp only [Run.F.fetch,some_ok,both_ok,cell_ok _ h,push,h.cell_app m ni,h.cell_app w ni,
    Run.F.exists_at,h.cell_app v (m.2 _ ni).1]
  rw [e _ ni]

theorem follow (tf : termMap M f) (tg : termMap M g) (tp : termMap M pc)
    (d : M.sub D M.omega) (e : M.sub E M.omega) (u : regVec M A)
    (nk : nat M k) (mp : M.Map P (M.succ k) M.omega) (mr : M.Map R (M.succ k) B)
    (rows : ∀ i, M.mem i (M.succ k) → regVec M (M.app R i))
    (init : ∃ V, live M G (pc (M.app P M.empty)) V ∧
      tapeRep M f D (M.app R M.empty) V ∧ tapeRep M g E A V)
    (next : ∀ i V, M.mem i k → live M G (pc (M.app P i)) V →
      tapeRep M f D (M.app R i) V → tapeRep M g E A V →
      ∃ W, live M G (pc (M.app P (M.succ i))) W ∧
        tapeRep M f D (M.app R (M.succ i)) W ∧ tapeRep M g E A W) :
    ∃ V, live M G (pc (M.app P k)) V ∧ tapeRep M f D (M.app R k) V ∧ tapeRep M g E A V := by
  obtain ⟨F,mf,wf⟩ := tf
  obtain ⟨L,ml,wl⟩ := tg
  obtain ⟨J,mj,wj⟩ := tp
  let s := push (M.succ k) (push P (push J (push R (push M.omega
    (push G (push F (push D (push L (push E fun _ => A)))))))))
  let form := Formula.imp (.mem 0 1) (Run.F.fetch 2 0 (Run.F.fetch 4 0
    (Run.F.fetch 6 2 (someQ (both (liveF 9 10 2 0)
      (both (tapeRepF 11 12 1 0) (tapeRepF 13 14 15 0)))))))
  have t : ∀ i, nat M i → M.mem i (M.succ k) → ∃ V,
      live M G (pc (M.app P i)) V ∧ tapeRep M f D (M.app R i) V ∧ tapeRep M g E A V := by
    refine h.omega_induction _ form s ?_ (fun _ => init) ?_
    · intro i
      unfold form
      rw [imp_ok,mem_ok]
      apply imp_congr_right
      intro ik
      change M.mem i (M.succ k) at ik
      simp only [Run.F.fetch,some_ok,both_ok,cell_ok _ h,push,s,h.cell_app mp ik,
        h.cell_app mr ik,h.cell_app mj (mp.2 _ ik).1,Run.F.exists_at,wj _ (mp.2 _ ik).1]
      apply exists_congr
      intro v
      rw [live_ok h _ _ _ _ _ rfl]
      refine and_congr_right fun l => ?_
      rw [tapeRep_ok h _ 11 12 1 0 (f := f) mf wf d (rows _ ik) l.1,
        tapeRep_ok h _ 13 14 15 0 (f := g) ml wl e u l.1]
      rfl
    intro i ni ih l
    have t := (h.step_le nk ni).mp l
    obtain ⟨v,a,b,c⟩ := ih ((h.succ_iff ..).mpr (.inr t))
    exact next i v t a b c
  exact t _ nk ((h.succ_iff ..).mpr (.inl rfl))
end Brief824.Degree
