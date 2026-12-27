import IU4101LockFrozen

open IU4101LookupBank IU4101UniformRawLeaf IU4101RenderedObservation IU4101MovedCoordinate
open IU4101SafeRungCutoff IU4101WholeRosterCutoff IU4101ExtractOldPaths IU4101LimitMarkerDigits
open IU4101BottomBoard
open IU4101DistinctRows IU4101ProjectedRoster IU4101ContinuationRoster IU4101LateSlotsFresh
open IU4101RungSpacing IU4101DistinctOldMatches IU4101CanonicalRawPoint IU4101LookupPoolAlignment
open IU4101RecordKeyFilter
open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101OrdinalAlphabet IU4101PhysicalEdgeRows IU4101LimitActualPath
open IU4101ConeSupport IU4101LimitLocation IU4101FrozenAncestors IU4101PhysicalFreeze IU4101TypedGuardTests
open IU4101TwoSortStage IU4101NumericBorel IU4101OrderedNumericWords IU4101DepthSort
open IU4101DemandCoordinates IU4101SortedDemandClosure IU4101ContinuationDenseLean
open IU4101SignedDemandRoster IU4101CoreRequestSequence IU4101SingleMatching
open IU4101SingleTreeDock IU4101TemporaryTreeCompletion IU4101MatchingCertificate
open IU4101FreezeRoster IU4101ClosedPathFreeze IU4101FiniteTreeExtension IU4101FiniteBasis
open IU4101ClosedShapeCode IU4101SignedBasis IU4101Fusion IU4102.Native Classical
noncomputable section
namespace IU4101Lock
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 50000000
set_option maxRecDepth 17500

variable {P : RawPlan M} {L W U x y : M.obj} {w p q : N M}


def window (P : RawPlan M) (c : N M) :=
  S (stack (fun j => lo (hi (hi (numeric P (readAtom c j))))) (lo c))

theorem in_window (P : RawPlan M) (c : N M) {j : N M} (h : j < lo c) :
    lo (hi (hi (numeric P (readAtom c j)))) < window P c :=
  ltS.mpr (stack_traces_bound (f:=fun i => lo (hi (hi (numeric P (readAtom c i)))))
    (graph_exists (numeric_code P ((Num.const c).look (Num.norm (V.root M))).pred.lo).hi.hi.lo) h)

def constantLength (n : N M) := graphSet M.omega (fun _ => n.v)

theorem length_constant (n j : N M) : pathLen (constantLength n) j = n := by
  obtain ⟨g,v⟩ := built_graph M.omega (P:=IU4102.el M.omega) (V.const (A:=base M) n.v)
    (fun _ _ => n.ok)
  unfold pathLen constantLength
  rw [read_old g ((v j.v _).mpr ⟨j.ok,rfl⟩),asN_v]

/-- The finite locks for the next scheduled vertex. The bottom clause
retains the requested digits and the path clause matches the exact
physical prefix slots, not merely their digits. -/
structure Locks (P : RawPlan M) (L W x y : M.obj) (w n : N M) : Prop where
  edges : Incidence P x y w
  base : ∀ r k l : N M, Meets w (cp r k) (cp r l) → IU4102.void (rank P.I r) →
    ∀ d : N M, d < n → ∀ m, RawTest x (rank P.I r) k.v d.v m ↔ RawTest y (rank P.I r) l.v d.v m
  path : ∀ r k l : N M, Meets w (cp r k) (cp r l) → IU4102.lim (rank P.I r) →
    ∀ d : N M, d < n → Meets w (slot P L W r (rawPath (rank P.I r) x k) d)
      (slot P L W r (rawPath (rank P.I r) y l) d)

theorem match_index {r k l : N M} (mt : Meets w (cp r k) (cp r l))
    (li : IU4102.lim (rank P.I r)) :
    ∃ j, j < len P w ∧ distinctPair P w j = cp (cp r k) (cp r l) := by
  obtain ⟨i,iw,eq⟩ := mt
  have good : limitMatch P w i := by rwa [limitMatch,eq,lo_cp,lo_cp]
  obtain ⟨j,hj,e⟩ := (member_positions (limit_match_code P (Num.const w)) (lo w) i).mpr ⟨iw,good⟩
  exact (old_match_cover P w _).mpr ⟨j,hj,(congrArg (look w) e).trans eq⟩

theorem digit_read (hx : M.mem x P.X) {i : M.obj} (ia : M.mem i P.a)
    (zero : IU4102.void i) (k : N M) (d m : M.obj) :
    RawTest x i k.v d m ↔ IU4102.val (read M (read M x i) k.v) d m := by
  have raw := (P.raw _).mp hx
  have h := legal_read_old raw.family ia
  exact rawTestDigit raw h (raw.roster h) (legal_read_old (raw.roster h) k.ok) (.inl zero)

variable (s : Setting M) {v : M.obj} {c : N M}

theorem keep_paths (n : N M)
    (rows : Roster s.P s.L s.W (rankRows s.P w) (Out s.P x w false) (Out s.P y w true)
      (early s x v w c) c (len s.P w)) {r k l : N M}
    (mt : Meets w (cp r k) (cp r l)) (li : IU4102.lim (rank s.P.I r))
    {d : N M} (dn : d < n) :
    Meets (long s x v y (constantLength n) w c)
      (slot s.P s.L s.W r (rawPath (rank s.P.I r) x k) d)
      (slot s.P s.L s.W r (rawPath (rank s.P.I r) y l) d) := by
  obtain ⟨j,hj,eq⟩ := match_index mt li
  let Z := constantLength n
  have dh : d < plus c (pathLen Z j) := by
    rw [length_constant]
    exact tll dn (leQ _ _)
  have m : Meets (long s x v y Z w c)
      (slot s.P s.L s.W (ranked (rankRows s.P w) j) (read M (Out s.P x w false) j.v) d)
      (slot s.P s.L s.W (ranked (rankRows s.P w) j) (read M (Out s.P y w true) j.v) d) := by
    apply (run_membership _ _ _ _ _ _ _ _ _ _ _ _).mpr
    rcases split_sum c _ d dh with h|⟨a,ah,rfl⟩
    · exact .inl (rows.earlier _ _ hj h)
    · exact .inr ⟨j,a,hj,ah,rfl,rfl⟩
  simpa only [Out,rank_read s.P w hj,path_read s.P x w false hj,path_read s.P y w true hj,
    eq,lo_cp,hi_cp,ite_true,Bool.false_eq_true,ite_false] using m

theorem long_locks (n : N M) (hx : M.mem x s.P.X) (hv : M.mem v s.P.X) (hy : M.mem y s.P.X)
    (act : TreeAction M.omega s.P.a s.L s.W U) (move : MovedDiagram M.omega s.P.a s.L s.W U x v)
    (old : ClosedShape s.P s.L s.W w) (com : Completes s.P.a s.P.I U w)
    (safe : Clear s w c)
    (rows : Roster s.P s.L s.W (rankRows s.P w) (Out s.P x w false) (Out s.P y w true)
      (early s x v w c) c (len s.P w))
    (bottom : ∀ l : N M, TargetUsed w (cp (rankIndex s.P s.z) l) →
      read M (read M y s.z) l.v = read M (read M v s.z) l.v)
    (inc : Incidence s.P x y (early s x v w c)) :
    Locks s.P s.L s.W x y (long s x v y (constantLength n) w c) n := by
  refine ⟨preserve_incidence s old safe inc,?_,?_⟩
  · intro r k l mt z d _ m
    rcases old_or_rung s old safe mt with a|⟨_,i,pr⟩
    · have idr := IU4103.emptyEq s.P.H z s.zero
      have ar : active s.P r := by simpa only [lo_cp] using old.2.2 _ _ a
      have loc : rankIndex s.P s.z = r := by rw [← idr]; exact rank_index_read ar
      have hit : TargetUsed w (cp (rankIndex s.P s.z) l) := by rw [loc]; exact ⟨_,a⟩
      have slot : Pinned s.P w s.z k.v l.v := ⟨s.za,k,l,rfl,rfl,by rwa [loc]⟩
      rw [idr]
      apply (bottom_test_iff act hx hv move (slot.moved com) s.zero).symm.trans
      rw [digit_read hv s.za s.zero,digit_read hy s.za s.zero,bottom _ hit]
    · rw [lo_cp] at pr
      exact (z _ (IU4103.succMem pr)).elim
  · intro r k l mt li d dn
    rcases old_or_rung s old safe mt with a|⟨_,i,pr⟩
    · exact keep_paths s n rows a li dn
    · rw [lo_cp] at pr
      exact (li.2 ⟨_,pr⟩).elim

end IU4101Lock
