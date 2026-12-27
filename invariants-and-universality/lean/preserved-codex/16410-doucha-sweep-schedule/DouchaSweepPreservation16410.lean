import DouchaDepthSchedule16410

/-! Local value preservation for the checked one-depth schedule, and
the exceptional last identity when its intervals cover the full word. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 42000000
set_option maxRecDepth 14000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric
variable {M : ZFCModel.{0}}

private theorem level_bounds {U : GroupCode M}
    {B n scan N space parent depth paths lo hi val level len A ro i : M.obj}
    (hn : M.mem n M.omega) (positive : level ≠ M.empty)
    (T : InternalEvalTreeCode M U B n scan N space parent depth paths lo hi val)
    (D : DepthRoster M N depth lo hi level len A ro) (ii : M.mem i len) :
    M.mem (M.app ro i) N ∧ M.mem (LevelStart M ro lo i) (LevelEnd M ro hi i) ∧
      M.mem (LevelEnd M ro hi i) M.omega ∧ M.mem (LevelStart M ro lo i) M.omega := by
  have u := (D.levelSet _).mp (D.map.2 _ ii).1
  have ne : M.app ro i ≠ M.empty := by
    intro eq
    have d := u.2
    rw [eq,T.parentCode.depthRoot] at d
    exact positive d.symm
  have hω := M.omega_ord.1 _ (M.laws.infinity.1.2 _ hn) _ (T.hiMap.2 _ u.1).1
  have interior := T.nonempty_nonroot _ u.1 ne
  exact ⟨u.1,interior,hω,M.omega_ord.1 _ hω _ interior⟩

private theorem earlier_below_right {U : GroupCode M}
    {B n scan N space parent depth paths lo hi val level len A ro i j : M.obj}
    (hn : M.mem n M.omega) (positive : level ≠ M.empty)
    (T : InternalEvalTreeCode M U B n scan N space parent depth paths lo hi val)
    (D : DepthRoster M N depth lo hi level len A ro) (ii : M.mem i len) (jj : M.mem j len)
    (ij : M.mem i j) :
    M.mem (LevelEnd M ro hi i) (LevelEnd M ro hi j) := by
  have b := level_bounds hn positive T D jj
  have sep : CutLE M (LevelEnd M ro hi i) (LevelStart M ro lo j) := D.separated _ _ ii jj ij
  exact sep.elim (fun eq => eq.symm ▸ b.2.1)
    (fun lt => M.omega_ord.2.1 _ b.2.2.1 _ b.2.1 _ lt)

/-- A right sweep advances in increasing rank. Even at an equality
between adjacent intervals, the active cut is the following right end. -/
theorem right_step_preserves_earlier {U : GroupCode M} {F : GroupCode M}
    {n scan N space parent depth paths lo hi val level len A ro i j a new : M.obj}
    (hn : M.mem n M.omega) (positive : level ≠ M.empty)
    (T : InternalEvalTreeCode M U F.carrier n scan N space parent depth paths lo hi val)
    (D : DepthRoster M N depth lo hi level len A ro) (ii : M.mem i len) (jj : M.mem j len)
    (ij : M.mem i j) (read : NodeValueReadback M F N lo hi val (LevelEnd M ro hi j) a new) :
    M.app new (M.app ro i) = M.app val (M.app ro i) := by
  have b := level_bounds hn positive T D ii
  have c := level_bounds hn positive T D jj
  have hi := earlier_below_right hn positive T D ii jj ij
  have lo := M.omega_ord.2.1 _ c.2.2.1 _ hi _ b.2.1
  exact read.unchanged _ b.1 (fun e => not_self M _ (e ▸ lo)) (fun e => not_self M _ (e ▸ hi))

/-- A left sweep advances in decreasing rank: an already processed
right neighbour cannot have either endpoint on the active left cut. -/
theorem left_step_preserves_later {U : GroupCode M} {F : GroupCode M}
    {n scan N space parent depth paths lo hi val level len A ro i j a new : M.obj}
    (hn : M.mem n M.omega) (positive : level ≠ M.empty)
    (T : InternalEvalTreeCode M U F.carrier n scan N space parent depth paths lo hi val)
    (D : DepthRoster M N depth lo hi level len A ro) (ii : M.mem i len) (jj : M.mem j len)
    (ji : M.mem j i) (read : NodeValueReadback M F N lo hi val (LevelStart M ro lo j) a new) :
    M.app new (M.app ro i) = M.app val (M.app ro i) := by
  have eps : CutLE M (LevelEnd M ro hi j) (LevelStart M ro lo i) := D.separated j i jj ii ji
  have b := level_bounds hn positive T D ii
  have c := level_bounds hn positive T D jj
  have xl : M.mem (LevelStart M ro lo j) (LevelStart M ro lo i) :=
    eps.elim (fun eq => eq ▸ c.2.1) (fun lt => M.omega_ord.2.1 _ b.2.2.2 _ lt _ c.2.1)
  have xh := M.omega_ord.2.1 _ b.2.2.1 _ b.2.1 _ xl
  exact read.unchanged _ b.1 (fun e => not_self M _ (e ▸ xl)) (fun e => not_self M _ (e ▸ xh))

/-- Switching to the final left suffix is safe precisely because
the constructed split uses a strict gap, not just weak disjointness. -/
theorem left_step_preserves_right_prefix {U : GroupCode M} {F : GroupCode M}
    {n scan N space parent depth paths lo hi val level len A ro i j a new : M.obj}
    (hn : M.mem n M.omega) (positive : level ≠ M.empty)
    (T : InternalEvalTreeCode M U F.carrier n scan N space parent depth paths lo hi val)
    (D : DepthRoster M N depth lo hi level len A ro) (ii : M.mem i len) (jj : M.mem j len)
    (gap : M.mem (LevelEnd M ro hi i) (LevelStart M ro lo j))
    (read : NodeValueReadback M F N lo hi val (LevelStart M ro lo j) a new) :
    M.app new (M.app ro i) = M.app val (M.app ro i) := by
  have b := level_bounds hn positive T D ii
  have c := level_bounds hn positive T D jj
  have lo := M.omega_ord.2.1 _ c.2.2.2 _ gap _ b.2.1
  exact read.unchanged _ b.1 (fun e => not_self M _ (e ▸ lo)) (fun e => not_self M _ (e ▸ gap))

private def RawStartState (M : ZFCModel.{0}) (ro lo scan id i : M.obj) : Prop :=
  ∀ t pos x, M.atPair ro i t → M.atPair lo t pos → M.atPair scan pos x → x = id

private theorem dRawStartState (M : ZFCModel.{0}) (ro lo scan id i : Nat) :
    M.D (fun e => RawStartState M (e ro) (e lo) (e scan) (e id) (e i)) := by
  unfold RawStartState
  repeat first | apply D.atPair | apply D.equal | apply D.every | apply D.imp

/-- In the full-cover exceptional case a right transfer at the last
cut is neither legal nor needed. Induct internally along the actual
ordered intervals to see that the last product is already identity. -/
theorem covered_last_value_is_identity (U : GroupCode M)
    {B n w scan N space parent depth paths lo hi val level len A ro last : M.obj}
    (T : InternalEvalTreeCode M U B n scan N space parent depth paths lo hi val)
    (P : WordScan U w n scan)
    (D : DepthRoster M N depth lo hi level len A ro)
    (embed : M.sub B U.carrier)
    (endAt : len = M.succ last)
    (initial : LevelStart M ro lo M.empty = M.empty)
    (final : LevelEnd M ro hi last = n)
    (adj : ∀ i, M.mem i last → LevelEnd M ro hi i = LevelStart M ro lo (M.succ i))
    (past : ∀ i, M.mem i last → M.app val (M.app ro i) = U.id)
    (total : M.app scan n = U.id) :
    M.app val (M.app ro last) = U.id := by
  have lastω := M.omega_ord.1 _ D.length _ (endAt.symm ▸ (M.mem_succ _ _).mpr (.inr rfl))
  have inLen (i : M.obj) (li : M.mem i last) : M.mem i len :=
    endAt.symm ▸ (M.mem_succ _ _).mpr (.inl li)
  have nodes (i : M.obj) (ii : M.mem i len) := ((D.levelSet _).mp (D.map.2 _ ii).1).1
  let env := push len (push ro (push lo (push scan (M.env U.id))))
  have all : ∀ i, M.mem i M.omega → M.mem i len → RawStartState M ro lo scan U.id i := by
    refine M.induct env (fun e => M.mem (e 0) (e 1) → RawStartState M (e 2) (e 3) (e 4) (e 5) (e 0))
      ((ZFCModel.D.atom M 0 1).imp (dRawStartState M 2 3 4 5 0)) ?_ ?_
    · intro _ t pos x rt lp px
      change M.atPair ro M.empty t at rt
      have tp := map_at D.map rt
      have lpos := map_at T.loMap (tp.symm ▸ lp)
      change M.app lo (M.app ro M.empty) = M.empty at initial
      exact (map_at P.map px).symm.trans ((congrArg (M.app scan) (lpos.symm.trans initial)).trans P.start)
    · intro i _ ih jump t pos x rt lp px
      change M.mem (M.succ i) len at jump
      change M.atPair ro (M.succ i) t at rt
      have il := insertion_predecessor_row lastω (endAt ▸ jump)
      have ii := inLen i il
      have tn := nodes i ii
      have eqAt := ih ii _ _ _ (D.map.2 _ ii).2 (T.loMap.2 _ tn).2
        (P.map.2 _ (T.loMap.2 _ tn).1).2
      have step := T.product (M.app ro i) tn
      have newCut := map_at T.loMap ((map_at D.map rt).symm ▸ lp)
      have c := (adj i il).trans newCut
      change M.app hi (M.app ro i) = pos at c
      have lastState : M.app scan (M.app hi (M.app ro i)) = U.id := by
        rw [past i il,eqAt] at step
        exact step.symm.trans ((U.unit_law _ U.unit_mem).1)
      exact (map_at P.map px).symm.trans ((congrArg (M.app scan) c.symm).trans lastState)
  have nn : M.mem last len := endAt.symm ▸ (M.mem_succ _ _).mpr (.inr rfl)
  have tn := nodes last nn
  have start := all last lastω nn _ _ _ (D.map.2 _ nn).2 (T.loMap.2 _ tn).2
    (P.map.2 _ (T.loMap.2 _ tn).1).2
  have prod := T.product _ tn
  change M.app hi (M.app ro last) = n at final
  rw [start,final,total] at prod
  exact ((U.unit_law _ (embed _ (T.valueMap.2 _ tn).1)).1).symm.trans prod

end IU16410.DouchaMixed

