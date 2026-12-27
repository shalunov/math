import IU4101LockPullback
import IU4101AlignedBottomFresh
open IU4101LookupBank IU4101UniformRawLeaf IU4101RenderedObservation IU4101MovedCoordinate
open IU4101SafeRungCutoff IU4101WholeRosterCutoff IU4101ExtractOldPaths IU4101LimitMarkerDigits
open IU4101BottomBoard
open IU4101DistinctRows IU4101ProjectedRoster IU4101ContinuationRoster IU4101LateSlotsFresh
open IU4101RungSpacing IU4101DistinctOldMatches IU4101CanonicalRawPoint IU4101LookupPoolAlignment
open IU4101RawCoordinates IU4101SelectedTail IU4101FreeSlotAction IU4101PhysicalChildFiber
open IU4101FreeFreshMatch IU4101PhysicalConeAction
open IU4101LimitFreshSlot IU4101CanonicalLimitPacket IU4101PathPrefixTransport IU4101CanonicalPaths
open IU4101CanonicalLimitRoster
open IU4101AlignedBottomFresh IU4101BottomWords IU4101CanonicalBottomBank IU4101CanonicalBottomMatches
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

theorem payload_digit {b e : M.obj}
    (bb : IU311Internal.ArrayOn M M.omega b) (eb : IU311Internal.ArrayOn M M.omega e)
    (near : IU311Internal.Near M n (read M e (S l).v) (read M b (S k).v))
    (j : N M) (jn : j < n) (m : M.obj) :
    IU4102.val (bottomDatum b k) j.v m ↔ IU4102.val (bottomDatum e l) j.v m := by
  let x : Real M := ⟨read M b (S k).v,(M.power_spec _ _).mp (bb.2 _ (S k).ok)⟩
  let y : Real M := ⟨read M e (S l).v,(M.power_spec _ _).mp (eb.2 _ (S l).ok)⟩
  have ex : view M (read M b (S k).v) = x := view_eq x
  have ey : view M (read M e (S l).v) = y := view_eq y
  have eq : M.mem j.v y.v ↔ M.mem j.v x.v := near j jn
  rw [bottom_datum_read,bottom_datum_read,ex,ey]
  simp only [bit,eq]

theorem fresh_digits (a : Actual s h D₀) (hd : M.mem d s.P.X) (hy : M.mem y s.P.X)
    (r l n w : N M) (zero : IU4102.void (rank s.P.I r)) :
    ∃ k, ¬ SourceUsed w (cp r k) ∧ ∀ j : N M, j < n → ∀ m,
      RawTest (read M h.F d) (rank s.P.I r) k.v j.v m ↔ RawTest y (rank s.P.I r) l.v j.v m := by
  obtain ⟨b,gb,_,br⟩ := original_board s.chart s.za s.zero hy
  let cap := bottomCap (Aligned h.p) s.z d w
  obtain ⟨m,large,near⟩ := dense_raw_payloads a.raw (gb.1.2 _ (S l).ok) n (S cap)
  obtain ⟨k,eq,fresh⟩ := fresh_value_slot (r:=r) a.raw word_zero
    (fun i hi => (M.empty_spec i hi).elim) (tll (next cap) large)
  have board := canonical_board_exact (z:=s.z) (D:=d) a.raw
  have pr : IU311Internal.Near M n (read M b (S l).v)
      (read M (canonicalBoard (Aligned h.p) s.z d) (S k).v) := by
    rw [board.2,eq]
    exact near _ _
  have hx := (IU4103.typed a.graph (legal_read_old a.graph hd)).2
  refine ⟨k,fresh,?_⟩
  intro j jn u
  rw [IU4103.emptyEq s.P.H zero s.zero,digit_read hx s.za s.zero,digit_read hy s.za s.zero,
    source_read s h a hd,bottom_read a.raw h.table s.trees s.zero s.allocation s.za,← br,
    read_old (bottom_roster_actual b).1 ((bottom_roster_actual b).2 l)]
  exact payload_digit board.1 gb.1 pr j jn u

end IU4101Lock
