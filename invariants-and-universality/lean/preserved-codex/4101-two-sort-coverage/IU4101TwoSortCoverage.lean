import IU4101ResidualScript

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101FiniteBasis
open IU4101BottomBoard IU4101TwoSortPhysical IU4101TwoSortStage IU4101RectangleRows IU4101TwoSortOpenStep
open IU4101DualSuccessorPlacement IU4101LookupPoolAlignment IU4101FirstSuccessorRestriction
open IU4101FirstSuccessorRecords IU4101BottomRecords IU4101ResidualScript IU4102.Native Classical
open IU4101RectangleGuard IU4101InternalEnumeration IU4101RawPayload
noncomputable section
namespace IU4101TwoSortCoverage
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 15500000
set_option maxRecDepth 9500
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def Distinct (F : N M → M.obj) (L : N M) :=
  ∀ j k : N M, j < lo L → k < lo L → j ≠ k → F (look L j) ≠ F (look L k)

theorem distinct_snoc {F : N M → M.obj} {L t : N M} (h : Distinct F L)
    (missing : ∀ j : N M, j < lo L → F (look L j) ≠ F t) : Distinct F (snoc L t) := by
  intro j k jh kh ne
  rw [snoc_len] at jh kh
  rcases ltS.mp jh with rfl|jh <;> rcases ltS.mp kh with rfl|kh
  · exact (ne rfl).elim
  · rw [snoc_read_last,snoc_read_old _ _ kh]
    exact (missing _ kh).symm
  · rw [snoc_read_old _ _ jh,snoc_read_last]
    exact missing _ jh
  · rw [snoc_read_old _ _ jh,snoc_read_old _ _ kh]
    exact h _ _ jh kh ne

def Occurs (F : N M → M.obj) (L t : N M) := ∃ j : N M, j < lo L ∧ F (look L j) = F t

theorem occurs_mono {F : N M → M.obj} {L L' t : N M} (h : Initial L L') :
    Occurs F L t → Occurs F L' t := by
  rintro ⟨j,jh,e⟩
  exact ⟨j,tll jh h.1,(congrArg F (h.2 j jh)).trans e⟩

theorem fill_one {F : N M → M.obj} {V : N M → Prop} {L t : N M}
    (oldDiff : Distinct F L) (oldValid : ∀ j : N M, j < lo L → V (look L j))
    (valid : V t) :
    ∃ L' : N M, Initial L L' ∧ Distinct F L' ∧
      (∀ j : N M, j < lo L' → V (look L' j)) ∧ Occurs F L' t := by
  by_cases h : Occurs F L t
  · exact ⟨L,initial_refl L,oldDiff,oldValid,h⟩
  · refine ⟨snoc L t,initial_snoc L t,distinct_snoc oldDiff (fun j jh e => h ⟨j,jh,e⟩),?_,?_⟩
    · intro j jh
      rw [snoc_len] at jh
      rcases ltS.mp jh with rfl|jh
      · rwa [snoc_read_last]
      · rw [snoc_read_old _ _ jh]
        exact oldValid _ jh
    · exact ⟨lo L,(snoc_len L t).symm ▸ next _,congrArg F (snoc_read_last L t)⟩

private theorem request_eq (A : M.obj) (j k : N M) (t : Real M) (i : N M)
    (h : requestBit A j k = 1 ↔ bit t i = 1) : requestBit A j k = bit t i := by
  unfold requestBit bit at *
  by_cases a : M.mem k.v (read M A j.v) <;> by_cases b : M.mem i.v t.v
  · simp [a,b]
  · simp [a,b,(nz (M:=M)).symm] at h
  · simp [a,b,(nz (M:=M)).symm] at h
  · simp [a,b]

/-- Coverage step on *the actual two symbolic rosters*, independently of the
    next dense-open step. A previously absent requested record is installed
    beyond the physical radius of the guard; already represented values are
    detected semantically, not by comparing their numerical presentations. -/
theorem cover_both (P : RawPlan M) {C B z s p K x q : M.obj}
    (basis : Refined P C B) (za : M.mem z P.a) (sa : M.mem s P.a)
    (zv : IU4102.void z) (one : IU4102.succ z s)
    (raw : IU311Internal.Raw M p K) (qX : M.mem q P.X)
    (rank w : N M) (table : Real M) (up : UpperArm table) (dn : LowerArm table)
    {L U : N M} (old : Exact (Aligned p) z s x q rank table L U)
    (qw : IU4102.row B w.v q) (t b : N M) (bv : Valid z s x b) :
    ∃ l u : N M, ∃ y, Initial L l ∧ Initial U u ∧ M.mem y P.X ∧
      Exact (Aligned p) z s x y rank table l u ∧ IU4102.row B w.v y ∧
      Occurs (outputAt (Aligned p) z x) l t ∧ Occurs (packedRecord z s x) u b := by
  let r := radius P z s w
  obtain ⟨l₀,u₀,il,iu,lb,ub,mat⟩ := fill_rectangle raw up dn (lower_of_real z q) (old.matches r) r
  obtain ⟨l,pl,dl,_,ol⟩ := fill_one (V:=fun _ => True) mat.lower_diff (fun _ _ => trivial) (t:=t) trivial
  obtain ⟨u,pu,du,vu,ou⟩ := fill_one mat.upper_diff mat.upper_valid bv
  let y := render P.a z s (Aligned p) x q rank table (frontier l) (frontier u)
  obtain ⟨yX,yr,ed,rest⟩ := render_actual (x:=x) rank table
    (frontier_inside l) (frontier_inside u) (aligned_raw raw).1 za sa zv one qX
  change M.mem y P.X at yX
  have lowerRead (i : N M) : read M (lowerOf z y) i.v = outputAt (Aligned p) z x (look l i) := by
    rw [lower_of_read]
    exact yr i
  have upperRead (i j : N M) : requestBit (read M y s) i j =
      bit table (edgeIndex z s x rank (look l j) (look u i)) :=
    request_eq _ _ _ _ _ ((rankone_test P sa one yX i j (0 : N M).v).symm.trans (ed i j))
  have guard : IU4102.row B w.v y := by
    apply (row_of_rectangles P basis za sa zv one qX yX w _ _ rest).mpr qw
    · intro k kh
      rw [lowerRead,pl.2 k (tll kh lb)]
      exact mat.lower_near k (tll kh lb)
    · intro i j ih jh
      rw [upperRead,pl.2 j (tll jh lb),pu.2 i (tll ih ub)]
      exact mat.edge i j (tll ih ub) (tll jh lb)
  exact ⟨l,u,y,initial_trans il pl,initial_trans iu pu,yX,
    ⟨dl,du,vu,fun j _ => lowerRead j,fun j k _ _ => (upperRead j k).symm⟩,guard,ol,ou⟩

theorem grow_frontiers (P : RawPlan M) {C B z s p K x q : M.obj}
    (basis : Refined P C B) (za : M.mem z P.a) (sa : M.mem s P.a)
    (zv : IU4102.void z) (one : IU4102.succ z s)
    (raw : IU311Internal.Raw M p K) (qX : M.mem q P.X)
    (rank w n : N M) (table : Real M) (up : UpperArm table) (dn : LowerArm table)
    {L U : N M} (old : Exact (Aligned p) z s x q rank table L U)
    (qw : IU4102.row B w.v q) :
    ∃ l u : N M, ∃ y, Initial L l ∧ Initial U u ∧ M.mem y P.X ∧
      Exact (Aligned p) z s x y rank table l u ∧ IU4102.row B w.v y ∧
      n ≤ lo l ∧ n ≤ lo u := by
  let r := radius P z s w
  obtain ⟨l,u,il,iu,lb,ub,mat⟩ :=
    fill_rectangle raw up dn (lower_of_real z q) (old.matches r) (cp r n)
  obtain ⟨yX,ex⟩ := exact_from_render P (aligned_raw raw).1 za sa zv one qX mat
  have row' := (rendered_row P basis za sa zv one qX (aligned_raw raw).1 w rank table
    (ll (cpL r n) lb) (ll (cpL r n) ub) mat).2.mpr qw
  exact ⟨l,u,_,il,iu,yX,ex,row',ll (cpR r n) lb,ll (cpR r n) ub⟩

/-- A whole *finite stage*: preserve the prior physical row, cover any
    required actual bottom and upper semantic value, reach the designated
    physical frontiers, meet the exact next dense test, and lock a genuine
    raw-coordinate prefix for a subsequent fused limit. Only finitely
    many internal numerical codes are returned. -/
theorem next_joint_stage (P : RawPlan M) {C B z s G c D U Q p K x q : M.obj}
    (basis : Refined P C B) (za : M.mem z P.a) (sa : M.mem s P.a)
    (zv : IU4102.void z) (one : IU4102.succ z s)
    (chart : Chart P.X B G c) (dense : DenseChart G)
    (bank : RowBank P B z G c D U Q)
    (sections : IU311Internal.RawGoodSections M M.omega Q (Aligned p))
    (raw : IU311Internal.Raw M p K) (qX : M.mem q P.X)
    (hL : HasPaths P → Unbounded P.L)
    (rank w j n : N M) (table : Real M) (up : UpperArm table) (dn : LowerArm table)
    {L T : N M} (old : Exact (Aligned p) z s x q rank table L T)
    (qw : IU4102.row B w.v q) (t b : N M) (bv : Valid z s x b) :
    ∃ l u h f a : N M,
      let y := render P.a z s (Aligned p) x (residual P f a) rank table (frontier l) (frontier u)
      Initial L l ∧ Initial T u ∧ M.mem y P.X ∧ Exact (Aligned p) z s x y rank table l u ∧
      n ≤ lo l ∧ n ≤ lo u ∧
      Occurs (outputAt (Aligned p) z x) l t ∧ Occurs (packedRecord z s x) u b ∧
      Secures (P:=P) B y (HasPaths P) n h ∧
      (∀ r, IU4102.row B h.v r → IU4102.row B w.v r ∧ M.mem r (read M U j.v)) := by
  obtain ⟨l,u,y,il,iu,yX,ex,yr,coL,coU⟩ :=
    cover_both P basis za sa zv one raw qX rank w table up dn old qw t b bv
  obtain ⟨l',u',y',il',iu',yX',ex',yr',lb,ub⟩ :=
    grow_frontiers P basis za sa zv one raw yX rank w n table up dn ex yr
  obtain ⟨nrow,nsec⟩ := prefix_force P basis hL yX' n
  let w' := joinWord w nrow
  have w'Y : IU4102.row B w'.v y' := (basis.join w nrow y').mpr ⟨yr',nsec.1⟩
  obtain ⟨l'',u'',h,f,a,il'',iu'',qX'',ex'',hr,cert⟩ :=
    next_numeric_open P basis za sa zv one chart dense bank sections raw yX'
      (HasPaths P) (fun h => h) hL rank w' j table up dn ex' w'Y
  let y'' := render P.a z s (Aligned p) x (residual P f a) rank table (frontier l'') (frontier u'')
  have k : IU4102.row B nrow.v y'' := ((basis.join w nrow _).mp ((cert _ hr).1)).2
  refine ⟨l'',u'',h,f,a,initial_trans (initial_trans il il') il'',
    initial_trans (initial_trans iu iu') iu'',qX'',ex'',ll lb il''.1,ll ub iu''.1,
    occurs_mono (initial_trans il' il'') coL,occurs_mono (initial_trans iu' iu'') coU,
    ⟨hr,?_⟩,fun r rh => ⟨((basis.join w nrow r).mp (cert r rh).1).1,(cert r rh).2⟩⟩
  intro r rh
  have rz := nsec.2 r ((basis.join w nrow r).mp (cert r rh).1).2
  have yz := nsec.2 y'' k
  exact ⟨fun p i h => (yz.1 p i h).symm.trans (rz.1 p i h),
    fun i h => (yz.2 i h).symm.trans (rz.2 i h)⟩

end IU4101TwoSortCoverage
