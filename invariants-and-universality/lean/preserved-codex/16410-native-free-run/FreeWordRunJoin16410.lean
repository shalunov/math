import FreeWordInverse16410

/-! Actual finite stack runs and their composition along the existing
internal ordinal-offset concatenation. No group-law assertion. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5900000
set_option maxRecDepth 6000

namespace IU16410.FreeWord
open ZFCModel SINMetric
variable {M : ZFCModel.{0}}

structure FiniteRun (M : ZFCModel.{0}) (W opp word n start trace : M.obj) : Prop where
  map : M.Map trace (M.succ n) W
  start_eq : M.app trace M.empty = start
  step : ∀ i, M.mem i n →
    Step M opp (M.app trace i) (M.app word i) (M.app trace (M.succ i))

private theorem last_mem (n : M.obj) : M.mem n (M.succ n) :=
  (M.mem_succ _ _).mpr (.inr rfl)

private theorem zero_mem {n : M.obj} (hn : M.mem n M.omega) :
    M.mem M.empty (M.succ n) := by
  rcases M.omega_ord.2.2 _ _ M.laws.infinity.1.1 hn with e|h|h
  · exact (M.mem_succ _ _).mpr (.inr e)
  · exact (M.mem_succ _ _).mpr (.inl h)
  · exact (M.laws.empty_spec _ h).elim

private theorem next_mem {i n : M.obj} (hn : M.mem n M.omega) (hi : M.mem i n) :
    M.mem (M.succ i) (M.succ n) := by
  have si := M.laws.infinity.1.2 _ (M.omega_ord.1 _ hn _ hi)
  rcases M.omega_ord.2.2 _ _ si hn with e|h|h
  · exact (M.mem_succ _ _).mpr (.inr e)
  · exact (M.mem_succ _ _).mpr (.inl h)
  · rcases (M.mem_succ _ _).mp h with t|e
    · exact (not_self M _ (M.omega_ord.2.1 _ hn _ hi _ t)).elim
    · exact (not_self M _ (e ▸ hi)).elim

/-- The original all-index normalizer restricts to an actual bounded
input trace with the same original final state. -/
theorem NormalScan.to_finite {A W opp word n u : M.obj}
    (L : M.Map word n A) (hn : M.mem n M.omega) (U : NormalScan M W opp word n u) :
    ∃ trace, FiniteRun M W opp word n (M.ordered M.empty M.empty) trace ∧
      ∀ i, M.mem i (M.succ n) → M.app trace i = M.app u i := by
  obtain ⟨v,m,read⟩ := restrict_map U.map
    (M.omega_ord.1 _ (M.laws.infinity.1.2 _ hn))
  refine ⟨v,⟨m,(read _ (zero_mem hn)).trans U.start,fun i hi => ?_⟩,read⟩
  rw [read _ ((M.mem_succ _ _).mpr (.inl hi)),read _ (next_mem hn hi)]
  exact U.step L hn hi

/-- The exact composite trace is a model object on succ(offset k).
It has both input traces as the original indexed sections, including
their common boundary, and the prescribed final state. -/
theorem join_finite_runs {A W opp n k f l r input start p q : M.obj}
    (hn : M.mem n M.omega) (hk : M.mem k M.omega) (off : NatOffset M n f)
    (J : JoinedMap M A n k f l r input)
    (P : FiniteRun M W opp l n start p)
    (Q : FiniteRun M W opp r k (M.app p n) q) :
    ∃ out, FiniteRun M W opp input (M.app f k) start out ∧
      (∀ i, M.mem i (M.succ n) → M.app out i = M.app p i) ∧
      (∀ j, M.mem j (M.succ k) → M.app out (M.app f j) = M.app q j) ∧
      M.app out (M.app f k) = M.app q k := by
  obtain ⟨b,bm,bread⟩ := restrict_map P.map
    (show M.sub n (M.succ n) from fun i hi => (M.mem_succ _ _).mpr (.inl hi))
  obtain ⟨u,glue⟩ := join_maps off (M.laws.infinity.1.2 _ hk) bm Q.map
  have lm (i : M.obj) (hi : M.mem i (M.succ n)) : M.app u i = M.app p i := by
    rcases (M.mem_succ _ _).mp hi with prev|e
    · exact (glue.left i prev).trans (bread i prev)
    · subst i
      exact (congrArg (M.app u) off.start.symm).trans ((glue.right _ (zero_mem hk)).trans Q.start_eq)
  have um : M.Map u (M.succ (M.app f k)) W := off.step k hk ▸ glue.map
  refine ⟨u,⟨um,(lm _ (zero_mem hn)).trans P.start_eq,?_⟩,lm,glue.right,glue.right _ (last_mem k)⟩
  intro i hi
  rcases (nat_offset_partition off hk i).mp hi with left|⟨j,jk,fj⟩
  · rw [lm _ ((M.mem_succ _ _).mpr (.inl left)),lm _ (next_mem hn left),J.left _ left]
    exact P.step _ left
  · have ij := map_at off.map fj
    subst i
    have jω := M.omega_ord.1 _ hk _ jk
    rw [glue.right j ((M.mem_succ _ _).mpr (.inl jk)),← off.step j jω,
      glue.right _ (next_mem hk jk),J.right _ jk]
    exact Q.step _ jk

/-- An actual two-letter factor of a finite stack run does not move
its initial state when the letters are opposite. -/
theorem inverse_pair_run {A S W opp l p w a : M.obj}
    (I : Signed M A S opp) (ha : M.mem a S)
    (char : ∀ z, M.mem z W ↔ Code M S M.omega opp z)
    (run : FiniteRun M W opp l M.two w p)
    (zero : M.app l M.empty = a) (one : M.app l M.one = M.app opp a) :
    M.app p M.two = w := by
  have e0 : M.mem M.empty M.two :=
    (M.mem_succ _ _).mpr (.inl ((M.mem_succ _ _).mpr (.inr rfl)))
  have e1 : M.mem M.one M.two := (M.mem_succ _ _).mpr (.inr rfl)
  have w0 : Code M S M.omega opp (M.app p M.empty) :=
    (char _).mp (run.map.2 _ ((M.mem_succ _ _).mpr (.inl e0))).1
  have w1 : Code M S M.omega opp (M.app p M.one) :=
    (char _).mp (run.map.2 _ ((M.mem_succ _ _).mpr (.inl e1))).1
  have w2 : Code M S M.omega opp (M.app p M.two) :=
    (char _).mp (run.map.2 _ (last_mem M.two)).1
  have add := run.step _ e0
  have undo := run.step _ e1
  rw [zero] at add
  rw [one] at undo
  exact (step_opposite I ha w0 w1 w2 add undo).trans run.start_eq

private theorem prev_mem {i n : M.obj} (hn : M.mem n M.omega)
    (h : M.mem (M.succ i) (M.succ n)) : M.mem i n := by
  rcases (M.mem_succ _ _).mp h with before|e
  · exact M.omega_ord.2.1 _ hn _ before _ (last_mem i)
  · exact e ▸ last_mem i

/-- All actual traces with the same input and initial stack agree at
every index of the original finite domain. -/
theorem finite_run_agree {A W opp l n w p q : M.obj}
    (char : ∀ z, M.mem z W ↔ Code M A M.omega opp z)
    (hn : M.mem n M.omega) (P : FiniteRun M W opp l n w p)
    (Q : FiniteRun M W opp l n w q) :
    ∀ i, M.mem i (M.succ n) → M.app p i = M.app q i := by
  have agree : ∀ i, M.mem i M.omega → ∀ x y,
      M.atPair p i x → M.atPair q i y → x = y := by
    refine M.induct (push p (M.env q))
      (fun s => ∀ x y, M.atPair (s 1) (s 0) x → M.atPair (s 2) (s 0) y → x = y)
      (by sets16410) ?_ ?_
    · intro x y px qy
      exact (map_at P.map px).symm.trans (P.start_eq.trans
        (Q.start_eq.symm.trans (map_at Q.map qy)))
    · intro i _ ih x y px qy
      change M.atPair p (M.succ i) x at px
      change M.atPair q (M.succ i) y at qy
      have il := prev_mem hn (pair_domain P.map px).1
      have ii := (M.mem_succ _ _).mpr (.inl il)
      have eq := ih _ _ (P.map.2 _ ii).2 (Q.map.2 _ ii).2
      have pStep := P.step _ il
      rw [eq] at pStep
      have final := step_unique ((char _).mp (Q.map.2 _ ii).1)
        ((char _).mp (P.map.2 _ (next_mem hn il)).1)
        ((char _).mp (Q.map.2 _ (next_mem hn il)).1) pStep (Q.step _ il)
      exact (map_at P.map px).symm.trans (final.trans (map_at Q.map qy))
  intro i hi
  exact agree i (M.omega_ord.1 _ (M.laws.infinity.1.2 _ hn) _ hi) _ _ (P.map.2 _ hi).2 (Q.map.2 _ hi).2

/-- A genuine adjacent inverse pair can be inserted before any supplied
finite suffix without changing its final stack, from any initial
stack. The inserted trace exists internally and every trace of the
same combined input has that same final stack. -/
theorem insert_inverse_before_suffix {A S W opp a pair suffix input k f w p q : M.obj}
    (I : Signed M A S opp) (ha : M.mem a S)
    (char : ∀ z, M.mem z W ↔ Code M S M.omega opp z)
    (hk : M.mem k M.omega) (off : NatOffset M M.two f)
    (J : JoinedMap M S M.two k f pair suffix input)
    (P : FiniteRun M W opp pair M.two w p)
    (Q : FiniteRun M W opp suffix k w q)
    (zero : M.app pair M.empty = a) (one : M.app pair M.one = M.app opp a) :
    ∃ u, FiniteRun M W opp input (M.app f k) w u ∧
      (∀ trace, FiniteRun M W opp input (M.app f k) w trace →
        M.app trace (M.app f k) = M.app q k) := by
  have close := inverse_pair_run I ha char P zero one
  have two : M.mem M.two M.omega :=
    M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ M.laws.infinity.1.1)
  obtain ⟨u,U,_,_,last⟩ := join_finite_runs two hk off J P (close.symm ▸ Q)
  refine ⟨u,U,fun trace V => ?_⟩
  exact (finite_run_agree char (off.map.2 _ hk).1 V U _ (last_mem _)).trans last

end IU16410.FreeWord
