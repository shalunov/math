import IU4101LockCore
import IU4101LimitFreshSlot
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

variable {n r k l : N M} (s : Setting M) (h : Batch M) {D₀ d : M.obj}

/-- The word is extracted from the inverse image of the actual target
path, so even a nonstandard initial segment uses one coded function. -/
theorem inverse_prefix (hy : M.mem y s.P.X) (sh : ClosedShape s.P s.L s.W w)
    (ar : active s.P r) (li : IU4102.lim (rank s.P.I r))
    (rs : Rungs s.P s.L s.W y n w r l) :
    ∃ pref : N M, lo pref = n ∧ ∀ v, IU4103.maps v M.omega M.omega →
      (∀ j : N M, j < lo pref → read M v j.v = (look pref j).v) → ∀ j : N M, j < n →
        Meets w (slot s.P s.L s.W r v j) (slot s.P s.L s.W r (rawPath (rank s.P.I r) y l) j) := by
  obtain ⟨U,act,com⟩ := actual_temporary_completion s.trees sh
  obtain ⟨V',inv,rev⟩ := act.inverse s.P.H
  have tgt := raw_limit_maps hy ar li l
  obtain ⟨f,gf,e⟩ := inv.movePath s.P.H s.trees (active_mem ar) li tgt
  have mv := (act.pathReverse s.P.H inv rev s.trees (active_mem ar) li gf tgt).mpr ((e f).mpr rfl)
  let b := fun j : N M => asN M (read M f j.v)
  have inside : Inside b := graph_exists (Num.norm ((V.const f).rd (Num.norm (V.root M)).v))
  refine ⟨tab n b,lo_tab _ _,?_⟩
  intro v gv readV j jn
  have eq : slot s.P s.L s.W r v j = slot s.P s.L s.W r f j := by
    apply (slot_iff_prefix_digits s.trees ar li gv gf j).mpr
    intro i ij
    have il := llt ij jn
    have iw := (IU4103.typed gf (legal_read_old gf i.ok)).2
    rw [readV i (by rw [lo_tab]; exact il),look_tab inside il]
    exact congrArg N.v (asN_v (⟨read M f i.v,iw⟩ : N M))
  rw [eq]
  exact force_pair act sh com (active_slot s.trees ar li f j) (by simp only [slot,lo_cp])
    (slot_moves s.trees act ar li gf mv j) (rs li j jn)

/-- A fresh actual limit point realizing every required old rung.
No assertion on the incidences one rank above this limit. -/
theorem fresh_path (a : Actual s h D₀) (hd : M.mem d s.P.X)
    (hy : M.mem y s.P.X) (sh : ClosedShape s.P s.L s.W w)
    (ar : active s.P r) (li : IU4102.lim (rank s.P.I r))
    (rs : Rungs s.P s.L s.W y n w r l) :
    ∃ k, ¬ SourceUsed w (cp r k) ∧ ∀ j : N M, j < n →
      Meets w (slot s.P s.L s.W r (rawPath (rank s.P.I r) (read M h.F d) k) j)
        (slot s.P s.L s.W r (rawPath (rank s.P.I r) y l) j) := by
  obtain ⟨pref,_,lift⟩ := inverse_prefix s hy sh ar li rs
  let cap := limitCap s.P s.L s.W s.B s.C s.E d r w
  obtain ⟨k,eq,fresh⟩ := fresh_limit_slot s.trees s.zero s.allocation ar li
    (pref:=pref) (free:=0) (next cap)
  have path := (canonical_limit_paths (T:=s.T) (B:=s.B) (C:=s.C) (E:=s.E) (D:=d)
    a.raw h.table s.trees s.zero s.allocation (active_mem ar) li).1 k
  rw [rank_index_read ar,eq] at path
  have branchOK := actual_canonical_branch (B:=s.B) (C:=s.C) (E:=s.E) (D:=d)
    s.trees s.zero s.allocation ar li pref (S cap) 0
  refine ⟨k,fresh,?_⟩
  rw [source_read s h a hd,path]
  exact lift _ branchOK.1 branchOK.2.1

end IU4101Lock
