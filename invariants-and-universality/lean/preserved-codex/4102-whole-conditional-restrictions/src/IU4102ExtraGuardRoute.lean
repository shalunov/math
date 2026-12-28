import IU4102ExtraGuardBatch
import IU4101ChartAllCuts

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101CanonicalRawPoint
open IU4101RectangleGuard IU4101LookupPoolAlignment IU4101AlignedCore IU4101DualSuccessorPlacement
open IU4101BottomBoard IU4101BottomRecords IU4101CanonicalBottomBank IU4101ZeroPrefix
open IU4101Fusion IU4102.Native Classical
noncomputable section
namespace IU4102ExtraGuard
universe u
variable {M : Model.{u}}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 16000000
set_option maxRecDepth 13000

open IU4101Chart

/-- The tuple of real values of an actual finite tuple of bottom graphs. -/
def encodeTuple (n : N M) (x : M.obj) :=
  IU311Internal.tab M n.v (fun i => (IU4101ProductRows.zeroEncode (read M x i)).v)

theorem encode_spec (n : N M) (x : M.obj) :
    IU311Internal.On M n.v (encodeTuple n x) ∧
    ∀ i, M.mem i n.v → read M (encodeTuple n x) i =
      (IU4101ProductRows.zeroEncode (read M x i)).v :=
  IU311Internal.tab_spec n.v (FnV.rd ((V.const x).rd (V.root M))).tape.v

/-- Distinctness here is asserted on the original bottom objects themselves. -/
def OriginalGuard (z F T : M.obj) : Prop :=
  ∀ (n : N M) (x : M.obj), IU311Internal.On M n.v x → IU311Internal.Injects M n.v x →
    (∀ i, M.mem i n.v → ∃ d y, IU4102.val F d y ∧ RosterRange z y (read M x i)) →
    IU311Internal.ArrayOn M n.v (encodeTuple n x) ∧
    IU311Internal.Injects M n.v (encodeTuple n x) ∧
    IU311Internal.Pass M (read M T n.v) (encodeTuple n x)

theorem PayloadGuard.original {z F T : M.obj} (guard : PayloadGuard z F T)
    (decode : ∀ d y v, IU4102.val F d y → RosterRange z y v →
      graphOf (bit (IU4101ProductRows.zeroEncode v)) = v) : OriginalGuard z F T := by
  intro n x _ inj entries
  obtain ⟨on,read'⟩ := encode_spec n x
  have back (i : M.obj) (hi : M.mem i n.v) :
      graphOf (bit (view M (read M (encodeTuple n x) i))) = read M x i := by
    obtain ⟨d,y,dy,val⟩ := entries i hi
    rw [read' _ hi,view_eq]
    exact decode d y _ dy val
  have distinct : IU311Internal.Injects M n.v (encodeTuple n x) := by
    intro i j hi hj eq
    apply inj _ _ hi hj
    exact (back i hi).symm.trans ((congrArg (fun v => graphOf (bit (view M v))) eq).trans (back j hj))
  refine ⟨⟨on,?_⟩,distinct,guard n _ on distinct ?_⟩
  · intro i hi
    exact (IU311Internal.real_iff M _).mpr ⟨_,read' _ hi⟩
  intro i hi
  obtain ⟨d,y,dy,val⟩ := entries i hi
  exact ⟨d,y,dy,_,val,read' _ hi⟩

variable (s : Setting M) (h : Batch M) {D₀ T d y v : M.obj}

theorem prepared_decode (act : Actual s h D₀)
    (entry : RosterRange s.z (prepared (bookOf s h) d) v) :
    graphOf (bit (IU4101ProductRows.zeroEncode v)) = v := by
  obtain ⟨i,rfl⟩ := entry
  have read' : read M (read M (prepared (bookOf s h) d) s.z) i.v =
      bottomDatum (canonicalBoard (Aligned h.p) s.z d) i :=
    bottom_read act.raw h.table s.trees s.zero s.allocation s.za i
  rw [read',bottomDatum,encode_bottom_datum]

/-- The actual chart landing preserves the exact set of original rank-zero
objects. Roster positions are allowed to change. -/
theorem route_roster (act : Actual s h D₀) (dy : IU4102.val (route s h) d y) :
    SameRoster s.z (prepared (bookOf s h) d) y := by
  obtain ⟨hd,rfl⟩ := ((route_exact s h act).2 d y).mp dy
  have prep := (act.reads d _).mpr ⟨hd,rfl⟩
  obtain ⟨_,_,_,_,_,_,_,diagram⟩ := s.diagram
  obtain ⟨_,_,eq⟩ := landing s h act hd prep
  obtain ⟨dx,ux,ev⟩ := (diagram.atRank s.z _ _ s.za).mp (eq _ s.za)
  exact (genuine_evaluated_zero s.tower s.za s.zero diagram.family
    (fun u J h => ((diagram.eval u J).mp h).2) dx ux).mp ev

theorem route_payload (act : Actual s h D₀) (dy : IU4102.val (route s h) d y) (x : M.obj) :
    BottomPayload s.z y x ↔ PrintedRecord (Aligned h.p) s.z d x := by
  rw [← prepared_payload s h act d x]
  exact exists_congr (fun v => and_congr (route_roster s h act dy v).symm Iff.rfl)

theorem route_guard (act : Actual s h D₀) (guard : GuardedPool M T (Aligned h.p)) :
    PayloadGuard s.z (route s h) T := by
  intro n x on inj entries
  apply guard n x on inj
  intro i hi
  obtain ⟨d,y,dy,pay⟩ := entries i hi
  exact IU4101BottomExtension.printed_pool ((route_payload s h act dy _).mp pay)

theorem guarded_all_cuts (core : IU4101.Core M.omega s.P.X s.R D₀) (extra : TupleTests M T) :
    ∃ h : Batch M, Actual s h D₀ ∧ GuardedPool M T (Aligned h.p) ∧
      PayloadGuard s.z h.F T ∧ OriginalGuard s.z h.F T ∧
      PayloadGuard s.z (route s h) T ∧ OriginalGuard s.z (route s h) T ∧
      IU4102.graph (route s h) (IU4102.el s.P.X) (IU4102.el D₀) ∧
      IU4101.Borel M.omega s.R s.R (route s h) ∧
      ∀ b, IU4102.le b s.P.a → ∀ d t u v, IU4102.val (route s h) d u → IU4102.val (route s h) t v →
        (IU4102.meet s.J b d t ↔ IU4102.meet s.J b u v) := by
  obtain ⟨h,act,pool,prepared'⟩ := IU4102ExtraGuard.make_batch s core extra
  have routed := route_guard s h act pool
  refine ⟨h,act,pool,prepared',prepared'.original ?_,routed,routed.original ?_,all_cuts s h act⟩
  · intro d y v dy entry
    rw [((act.reads d y).mp dy).2] at entry
    exact prepared_decode s h act entry
  intro d y v dy entry
  exact prepared_decode s h act ((route_roster s h act dy v).mpr entry)

#print axioms PayloadGuard.original
#print axioms prepared_decode
#print axioms route_roster
#print axioms route_payload
#print axioms route_guard
#print axioms guarded_all_cuts
end IU4102ExtraGuard
