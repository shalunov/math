import FreeWordProduct16410

/-! Actual action invariance of a normalized finite word on arbitrary
reduced initial stacks. The induction reads the model's own finite
traces and uses the checked inverse-letter law at a pop. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8500000
set_option maxRecDepth 7000

namespace IU16410.FreeWord
open ZFCModel SINMetric
variable {M : ZFCModel.{0}}

private theorem last_mem (n : M.obj) : M.mem n (M.succ n) :=
  (M.mem_succ _ _).mpr (.inr rfl)

private theorem zero_in_succ {n : M.obj} (hn : M.mem n M.omega) :
    M.mem M.empty (M.succ n) := by
  rcases M.omega_ord.2.2 _ _ M.laws.infinity.1.1 hn with e|h|h
  · exact (M.mem_succ _ _).mpr (.inr e)
  · exact (M.mem_succ _ _).mpr (.inl h)
  · exact (M.laws.empty_spec _ h).elim

private theorem next_mem {i n : M.obj} (hn : M.mem n M.omega) (hi : M.mem i n) :
    M.mem (M.succ i) (M.succ n) := by
  have h := M.laws.infinity.1.2 _ (M.omega_ord.1 _ hn _ hi)
  rcases M.omega_ord.2.2 _ _ h hn with e|e|e
  · exact (M.mem_succ _ _).mpr (.inr e)
  · exact (M.mem_succ _ _).mpr (.inl e)
  · rcases (M.mem_succ _ _).mp e with j|j
    · exact (not_self M _ (M.omega_ord.2.1 _ hn _ hi _ j)).elim
    · exact (not_self M _ (j ▸ hi)).elim

private theorem prev_mem {i n : M.obj} (hn : M.mem n M.omega)
    (h : M.mem (M.succ i) (M.succ n)) : M.mem i n := by
  rcases (M.mem_succ _ _).mp h with before|e
  · exact M.omega_ord.2.1 _ hn _ before _ (last_mem i)
  · exact e ▸ last_mem i

/-- Appending a literal letter extends the action by precisely one step
from the same arbitrary starting stack. -/
theorem append_action {A W opp n f g a w p q : M.obj}
    (char : ∀ z, M.mem z W ↔ Code M A M.omega opp z) (hn : M.mem n M.omega)
    (F : M.Map f n A) (G : M.Map g (M.succ n) A)
    (pre : Prefix M f g) (last : M.atPair g n a)
    (P : FiniteRun M W opp f n w p) (Q : FiniteRun M W opp g (M.succ n) w q) :
    Step M opp (M.app p n) a (M.app q (M.succ n)) := by
  obtain ⟨s,sm,read⟩ := restrict_map Q.map
    (show M.sub (M.succ n) (M.succ (M.succ n)) from
      fun i hi => (M.mem_succ _ _).mpr (.inl hi))
  have trim : FiniteRun M W opp f n w s := by
    refine ⟨sm,(read _ (zero_in_succ hn)).trans Q.start_eq,fun i hi => ?_⟩
    have pre_i := map_at G (pre _ _ (F.2 i hi).2)
    rw [read i ((M.mem_succ _ _).mpr (.inl hi)),read _ (next_mem hn hi),← pre_i]
    exact Q.step _ ((M.mem_succ _ _).mpr (.inl hi))
  have same := (read n (last_mem _)).symm.trans (finite_run_agree char hn trim P n (last_mem _))
  have tip := Q.step n (last_mem _)
  rw [same,map_at G last] at tip
  exact tip

private def Acts (M : ZFCModel.{0}) (A W opp omega zTag start u v i : M.obj) : Prop :=
  ∃ x y, M.atPair u i x ∧ M.atPair v i y ∧ ProductRaw M A W opp omega zTag start x y

private theorem dActs (M : ZFCModel.{0}) (A W opp omega zTag start u v i : Nat) :
    M.D (fun s => Acts M (s A) (s W) (s opp) (s omega) (s zTag) (s start) (s u) (s v) (s i)) := by
  unfold Acts
  apply D.some
  apply D.some
  exact (D.atPair M (u+2) (i+2) 1).both ((D.atPair M (v+2) (i+2) 0).both
    (dProductRaw M (A+2) (W+2) (opp+2) (omega+2) (zTag+2) (start+2) 1 0))

/-- Executing a whole word from an arbitrary stack agrees with
executing its empty-start normalized result from that same stack.
The conclusion is the exact model-coded product witness. -/
theorem normal_action {A S W opp word n start u v : M.obj}
    (I : Signed M A S opp)
    (char : ∀ z, M.mem z W ↔ Code M S M.omega opp z)
    (Start : Code M S M.omega opp start) (hn : M.mem n M.omega)
    (P : FiniteRun M W opp word n (M.ordered M.empty M.empty) u)
    (Q : FiniteRun M W opp word n start v) :
    ProductRaw M S W opp M.omega M.empty start (M.app u n) (M.app v n) := by
  have all : ∀ i, M.mem i M.omega → M.mem i (M.succ n) →
      Acts M S W opp M.omega M.empty start u v i := by
    refine M.induct (push S (push W (push opp (push M.omega (push M.empty
      (push start (push u (push v (M.env (M.succ n))))))))))
      (fun s => M.mem (s 0) (s 9) →
        Acts M (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 0))
      ((D.atom M 0 9).imp (dActs M 1 2 3 4 5 6 7 8 0)) ?_ ?_
    · intro _
      obtain ⟨q,E,_⟩ := finite_run_from_stack char Start (empty_map S) M.laws.infinity.1.1
      have iz := zero_in_succ hn
      exact ⟨_,_,P.start_eq ▸ (P.map.2 _ iz).2,Q.start_eq ▸ (Q.map.2 _ iz).2,
        M.empty,M.empty,q,rfl,M.laws.infinity.1.1,empty_map S,
        (raw_run_iff (empty_map S) M.laws.infinity.1.1).mpr E,
        E.start_eq ▸ (E.map.2 _ (last_mem M.empty)).2⟩
    · intro i hi ih beyond
      change M.mem (M.succ i) (M.succ n) at beyond
      change M.mem i (M.succ n) → Acts M S W opp M.omega M.empty start u v i at ih
      change Acts M S W opp M.omega M.empty start u v (M.succ i)
      have inN := prev_mem hn beyond
      have here := (M.mem_succ _ _).mpr (.inl inN)
      obtain ⟨x,y,px,qy,r,k,p,eqX,kN,H,raw,yp⟩ := ih here
      have E := (raw_run_iff H kN).mp raw
      have left : M.app u i = M.ordered k r := (map_at P.map px).trans eqX
      have right : M.app p k = M.app v i := (map_at E.map yp).trans (map_at Q.map qy).symm
      have New := (char _).mp (P.map.2 _ beyond).1
      obtain ⟨j,g,eqNew,jN,G,_⟩ := New
      obtain ⟨q,F,out⟩ := finite_run_from_stack char Start G jN
      have ps := P.step _ inN
      rw [left,eqNew] at ps
      have nextQ := Q.step _ inN
      have v0 := (char _).mp (Q.map.2 _ here).1
      have v1 := (char _).mp (Q.map.2 _ beyond).1
      have goal : M.app q j = M.app v (M.succ i) := by
        rcases step_read.mp ps with ⟨eq,pre,b,tip,neg⟩|⟨eq,pre,tip,_⟩
        · subst k
          have s := append_action char jN G H pre tip F E
          rw [right] at s
          have negEq : M.app opp b = M.app word i := map_at I.map neg
          exact (step_opposite I (pair_domain H tip).2 out v0 v1 s (negEq.symm ▸ nextQ)).symm
        · subst j
          have s := append_action char kN H G pre tip E F
          rw [right] at s
          exact step_unique v0 out v1 s nextQ
      exact ⟨_,_,(P.map.2 _ beyond).2,(Q.map.2 _ beyond).2,g,j,q,eqNew,jN,G,
        (raw_run_iff G jN).mpr F,goal ▸ (F.map.2 _ (last_mem j)).2⟩
  obtain ⟨x,y,px,qy,h⟩ := all n hn (last_mem n)
  rw [map_at P.map px,map_at Q.map qy]
  exact h

end IU16410.FreeWord
