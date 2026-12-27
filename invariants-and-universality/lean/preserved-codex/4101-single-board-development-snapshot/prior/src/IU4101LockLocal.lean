import IU4101LockStable
open IU4101LookupBank IU4101UniformRawLeaf IU4101RenderedObservation IU4101MovedCoordinate
open IU4101SafeRungCutoff IU4101WholeRosterCutoff IU4101ExtractOldPaths IU4101LimitMarkerDigits
open IU4101BottomBoard
open IU4101DistinctRows IU4101ProjectedRoster IU4101ContinuationRoster IU4101LateSlotsFresh
open IU4101RungSpacing IU4101DistinctOldMatches IU4101CanonicalRawPoint IU4101LookupPoolAlignment
open IU4101RawCoordinates IU4101SelectedTail IU4101FreeSlotAction IU4101PhysicalChildFiber
open IU4101FreeFreshMatch IU4101PhysicalConeAction
open IU4101LimitFreshSlot IU4101CanonicalLimitPacket IU4101PathPrefixTransport IU4101CanonicalPaths
open IU4101CanonicalLimitRoster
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

variable {r k l n j : N M} (s : Setting M) (h : Batch M) {D₀ d v : M.obj}

theorem every_prefix (a : Actual s h D₀) (loc : Local (contextOf s h)) (hd : M.mem d s.P.X)
    (ar : active s.P r) (li : IU4102.lim (rank s.P.I r)) (n : N M) :
    Near (contextOf s h) d (fun x => Prefix s.P r k x (read M h.F d) n) := by
  let Q := fun n => Near (contextOf s h) d (fun x => Prefix s.P r k x (read M h.F d) n)
  have dc : D (base M) (fun t => Q (asN M t)) := by
    apply D.exN
    let A := base M
    let u := Num.norm (V.last A)
    apply D.and (seen_code s.P s.R s.B s.E (V.const d) u)
    apply D.all
    let z := V.last A.up
    apply D.imp (z.mem (V.const s.P.X))
    apply D.imp (seen_code s.P s.R s.B s.E z u.up)
    apply D.allN
    let j := Num.norm (V.last A.up.up)
    let p := (((V.const h.F).rd z.up).rd (V.const (rank s.P.I r))).rd (V.const k.v)
    exact (j.le (Num.norm (V.root M)).up.up.up).imp ((p.rd j.v).eq
      ((V.const (rawPath (rank s.P.I r) (read M h.F d) k)).rd j.v))
  apply D.ind (r:=Q) dc _ _ n
  · exact next_prefix s h a loc hd ar li (fun e => (e rfl).elim)
  · intro j old
    exact next_prefix s h a loc hd ar li (fun _ => (pred_s j).symm ▸ old)

theorem control_read (a : Actual s h D₀) (loc : Local (contextOf s h)) (hd : M.mem d s.P.X)
    (ar : active s.P r) (k n m : N M) :
    Near (contextOf s h) d (fun x => RawTest (read M h.F d) (rank s.P.I r) k.v n.v m.v ↔
      RawTest x (rank s.P.I r) k.v n.v m.v) := by
  have src (t : M.obj) (ht : M.mem t s.P.X) := (IU4103.typed a.graph (legal_read_old a.graph ht)).2
  by_cases zero : IU4102.void (rank s.P.I r)
  · obtain ⟨j,aj⟩ := filler s
    obtain ⟨U,b,act,fx,_,_,word,seen,run⟩ := known_read s h a loc hd ar aj aj k n m
    have eq (t : M.obj) (ht : M.mem t s.P.X) (st : Seen s.P s.R s.B s.E t word) :
        RawTest (read M h.F t) (rank s.P.I r) k.v n.v m.v ↔ b = 0 := by
      obtain ⟨y,hy,mv,e⟩ := run t ht st
      exact (bottom_test_iff act (src t ht) hy mv fx zero).symm.trans e
    exact ⟨word,seen,fun t ht st => (eq d hd seen).trans (eq t ht st).symm⟩
  by_cases succ : ∃ i, IU4102.succ i (rank s.P.I r)
  · obtain ⟨i,sp⟩ := succ
    obtain ⟨j,ij,aj⟩ := index_at s.P (s.trees.height.1 _ (active_mem ar) _ (IU4103.succMem sp))
    have aa : active s.P (lo (cp j n)) := by rwa [lo_cp]
    obtain ⟨U,b,act,fx,fy,_,word,seen,run⟩ := known_read s h a loc hd ar aa aa k n m
    simp only [Fixes,lo_cp,hi_cp,ij] at fy
    have eq (t : M.obj) (ht : M.mem t s.P.X) (st : Seen s.P s.R s.B s.E t word) :
        RawTest (read M h.F t) (rank s.P.I r) k.v n.v m.v ↔ b = 0 := by
      obtain ⟨y,hy,mv,e⟩ := run t ht st
      exact (successor_test_iff act (src t ht) hy mv fx sp fy).symm.trans e
    exact ⟨word,seen,fun t ht st => (eq d hd seen).trans (eq t ht st).symm⟩
  have li : IU4102.lim (rank s.P.I r) := ⟨zero,succ⟩
  obtain ⟨word,seen,run⟩ := every_prefix (k:=k) s h a loc hd ar li n
  refine ⟨word,seen,?_⟩
  intro t ht st
  have e := run t ht st n (.inl rfl)
  dsimp only [contextOf] at e ⊢
  rw [limit_bit s (src d hd) ar li,limit_bit s (src t ht) ar li,e]

theorem settled_of_local (a : Actual s h D₀) (loc : Local (contextOf s h)) :
    ¬ Unsettled (contextOf s h) := by
  rintro ⟨d,hd,j,ar,bad⟩
  apply bad
  have src (t : M.obj) (ht : M.mem t s.P.X) := (IU4103.typed a.graph (legal_read_old a.graph ht)).2
  obtain ⟨word,seen,run⟩ := control_read s h a loc hd ar (lo (hi j)) (lo (hi (hi j))) (hi (hi (hi j)))
  have eq (t : M.obj) (ht : M.mem t s.P.X) := ((s.basis.single (readLeaf s.P j) (read M h.F t)).1.symm.trans
    (physical_leaf s.P s.basis (q:=j) (r:=rank s.P.I (lo j)) ar (src t ht)))
  exact ⟨word,seen,fun t ht st => (eq d hd).trans ((run t ht st).trans (eq t ht).symm)⟩

/-- For exactly this batch, a finite original observation fixing each
individual prepared test is necessary and sufficient for Local. -/
theorem local_iff (a : Actual s h D₀) :
    Local (contextOf s h) ↔ ¬ Unsettled (contextOf s h) :=
  ⟨settled_of_local s h a,fun ok => (actual_finite s h a).resolve_right ok⟩

end IU4101Lock
