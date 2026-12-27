import DouchaDepthRoster16410

/-! A genuine one-depth choice of left/right order, including the
gapless full-cover case where the last interval needs no transfer. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 42000000
set_option maxRecDepth 14000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric
variable {M : ZFCModel.{0}}

def LevelStart (M : ZFCModel.{0}) (ro lo i : M.obj) : M.obj :=
  M.app lo (M.app ro i)
def LevelEnd (M : ZFCModel.{0}) (ro hi i : M.obj) : M.obj :=
  M.app hi (M.app ro i)

/-- The split case uses one exact strict internal gap. The left sweep
cannot change previously processed right-prefix values across that gap. -/
inductive DepthSweep (M : ZFCModel.{0}) (n len ro lo hi : M.obj) : Prop
  | empty : len = M.empty → DepthSweep M n len ro lo hi
  | right : (∀ i, M.mem i len → M.mem (LevelEnd M ro hi i) n) → DepthSweep M n len ro lo hi
  | left : (∀ i, M.mem i len → LevelStart M ro lo i ≠ M.empty) → DepthSweep M n len ro lo hi
  | split : ∀ q, M.mem q len →
      (∀ i, M.mem i q → M.mem (LevelEnd M ro hi i) n) →
      (∀ j, M.mem j len → CutLE M q j → LevelStart M ro lo j ≠ M.empty) →
      (∀ i j, M.mem i q → M.mem j len → CutLE M q j →
        M.mem (LevelEnd M ro hi i) (LevelStart M ro lo j)) →
      DepthSweep M n len ro lo hi
  | cover : ∀ last, len = M.succ last →
      LevelStart M ro lo M.empty = M.empty →
      LevelEnd M ro hi last = n →
      (∀ i, M.mem i last → LevelEnd M ro hi i = LevelStart M ro lo (M.succ i)) →
      (∀ i, M.mem i last → M.mem (LevelEnd M ro hi i) n) →
      DepthSweep M n len ro lo hi

private theorem zero_bound {i : M.obj} (iw : M.mem i M.omega) : CutLE M M.empty i := by
  rcases M.omega_ord.2.2 _ _ M.laws.infinity.1.1 iw with eq|h|h
  · exact .inl eq
  · exact .inr h
  · exact (M.laws.empty_spec _ h).elim

private theorem le_lt {a b c : M.obj} (cw : M.mem c M.omega) (x : CutLE M a b) (y : M.mem b c) :
    M.mem a c := x.elim (fun eq => eq.symm ▸ y) (fun lt => M.omega_ord.2.1 _ cw _ y _ lt)

private theorem lt_le {a b c : M.obj} (cw : M.mem c M.omega) (x : M.mem a b) (y : CutLE M b c) :
    M.mem a c := y.elim (fun eq => eq ▸ x) (fun lt => M.omega_ord.2.1 _ cw _ lt _ x)

/-- A checked schedule choice on the actual sorted level roster.
No externally enumerated interval components are needed. -/
theorem depth_sweep_schedule {U : GroupCode M}
    {B n scan N space parent depth paths lo hi val level len A ro : M.obj}
    (hn : M.mem n M.omega) (positive : level ≠ M.empty)
    (T : InternalEvalTreeCode M U B n scan N space parent depth paths lo hi val)
    (D : DepthRoster M N depth lo hi level len A ro) :
    DepthSweep M n len ro lo hi := by
  classical
  rcases M.pred len D.length with empty|⟨last,lastω,eLast⟩
  · exact .empty empty
  let L (i : M.obj) := LevelStart M ro lo i
  let H (i : M.obj) := LevelEnd M ro hi i
  have zLen : M.mem M.empty len := eLast.symm ▸ collapse_zero_bound lastω
  have mLen : M.mem last len := eLast.symm ▸ (M.mem_succ _ _).mpr (.inr rfl)
  have inNode (i : M.obj) (in' : M.mem i len) :=
    (D.levelSet _).mp (D.map.2 _ in').1
  have interior (i : M.obj) (in' : M.mem i len) : M.mem (L i) (H i) := by
    have ni := inNode i in'
    apply T.nonempty_nonroot _ ni.1
    intro e
    exact positive (ni.2.symm.trans ((congrArg (M.app depth) e).trans T.parentCode.depthRoot))
  have hiTop (i : M.obj) (in' : M.mem i len) : M.mem (H i) (M.succ n) :=
    (T.hiMap.2 _ (inNode i in').1).1
  have hiω (i : M.obj) (in' : M.mem i len) : M.mem (H i) M.omega :=
    M.omega_ord.1 _ (M.laws.infinity.1.2 _ hn) _ (hiTop i in')
  have loN (i : M.obj) (in' : M.mem i len) : M.mem (L i) n :=
    collapse_cut_below hn (hiTop i in') (interior i in')
  have lw (i : M.obj) (in' : M.mem i len) : M.mem (L i) M.omega :=
    M.omega_ord.1 _ hn _ (loN i in')
  have earlierEnd (i j : M.obj) (ii : M.mem i len) (jj : M.mem j len) (ij : M.mem i j) :
      M.mem (H i) (H j) :=
    le_lt (hiω j jj) (D.separated _ _ ii jj ij) (interior j jj)
  have upto (i : M.obj) (ii : M.mem i len) : CutLE M i last := by
    have p : M.mem i (M.succ last) := eLast ▸ ii
    exact ((M.mem_succ _ _).mp p).elim Or.inr Or.inl
  have beforeLast (i : M.obj) (lt : M.mem i last) : M.mem i len :=
    eLast.symm ▸ (M.mem_succ _ _).mpr (.inl lt)
  have beforeEnd (endAt : H last = n) (i : M.obj) (il : M.mem i last) : M.mem (H i) n :=
    endAt ▸ earlierEnd i last (beforeLast i il) mLen il
  rcases (M.mem_succ _ _).mp (hiTop last mLen) with tail|endAt
  · exact .right (fun i ii => (upto i ii).elim (fun eq => eq.symm ▸ tail)
      (fun il => M.omega_ord.2.1 _ hn _ tail _ (earlierEnd i last ii mLen il)))
  · by_cases z : L M.empty = M.empty
    · by_cases gap : ∃ i, M.mem i last ∧ M.mem (H i) (L (M.succ i))
      · obtain ⟨g,gl,sg⟩ := gap
        let q := M.succ g
        have ql : CutLE M q last := collapse_succ_le lastω gl
        have qLen : M.mem q len := ql.elim (fun e => e.symm ▸ mLen) (beforeLast q)
        have prev (i : M.obj) (iq : M.mem i q) : M.mem (H i) (L q) := by
          have p : M.mem i (M.succ g) := iq
          rcases (M.mem_succ _ _).mp p with lt|eq
          · exact M.omega_ord.2.1 _ (lw q qLen) _ sg _
              (earlierEnd i g (beforeLast i (M.omega_ord.2.1 _ lastω _ gl _ lt)) (beforeLast g gl) lt)
          · exact eq.symm ▸ sg
        have far (i j : M.obj) (iq : M.mem i q) (jj : M.mem j len) (qj : CutLE M q j) :
            M.mem (H i) (L j) :=
          lt_le (lw j jj) (prev i iq) (qj.elim (fun e => .inl (congrArg L e))
            (fun lt => .inr ((D.increasing _ _ qLen jj).mp lt)))
        refine .split q qLen (fun i iq => M.omega_ord.2.1 _ hn _ (loN q qLen) _ (prev i iq)) ?_ far
        intro j jj qj
        exact nonempty_set (far g j ((M.mem_succ _ _).mpr (.inr rfl)) jj qj)
      · refine .cover last eLast z endAt ?_ (beforeEnd endAt)
        intro i il
        have nxt : M.mem (M.succ i) len :=
          (collapse_succ_le lastω il).elim (fun e => e.symm ▸ mLen) (beforeLast _)
        have sep := D.separated i (M.succ i) (beforeLast i il) nxt ((M.mem_succ _ _).mpr (.inr rfl))
        exact sep.elim id (fun lt => (gap ⟨i,il,lt⟩).elim)
    · apply DepthSweep.left
      intro i ii
      have iw := M.omega_ord.1 _ D.length _ ii
      rcases zero_bound iw with eq|lt
      · exact eq ▸ z
      · exact nonempty_set ((D.increasing _ _ zLen ii).mp lt)

end IU16410.DouchaMixed

