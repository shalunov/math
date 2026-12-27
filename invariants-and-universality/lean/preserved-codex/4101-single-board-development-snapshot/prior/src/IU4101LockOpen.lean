import IU4101LockPayload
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

/-- Pull the old source roster back along any coded injection and
bound that numerical list internally. -/
theorem spare {f : Fn M} (df : MapCode f) (inj : ∀ i j, f i = f j → i = j) (w r : N M) :
    ∃ k, ¬ SourceUsed w (cp r (f k)) := by
  let a := fun i : N M => pick 0 (fun j => f j = hi (lo (look w i)))
  have ia : Inside a := by
    apply graph_exists
    apply Num.pick
    exact (df (Num.norm (V.last (base M)))).eq
      ((Num.const w).look (Num.norm (V.root M)).up).lo.hi
  let k := S (stack a (lo w))
  refine ⟨k,?_⟩
  rintro ⟨v,i,iw,hit⟩
  have eq : a i = k := by
    unfold a
    rw [hit,lo_cp,hi_cp]
    exact pick_spec (y:=k) (p:=fun j => f j = f k) rfl (fun j => inj j k)
  have b := stack_traces_bound ia iw
  rw [eq] at b
  exact nlt b (next _)

def Vertex (P : RawPlan M) (L W x y : M.obj) (n w r k l : N M) :=
  ¬ SourceUsed w (cp r k) ∧
  (IU4102.void (rank P.I r) → ∀ d : N M, d < n → ∀ m,
    RawTest x (rank P.I r) k.v d.v m ↔ RawTest y (rank P.I r) l.v d.v m) ∧
  (IU4102.lim (rank P.I r) → ∀ d : N M, d < n →
    Meets w (slot P L W r (rawPath (rank P.I r) x k) d) (slot P L W r (rawPath (rank P.I r) y l) d))

theorem successor_vertex (pred : ∃ i, IU4102.succ i (rank P.I r))
    (fresh : ¬ SourceUsed w (cp r k)) : Vertex P L W x y n w r k l := by
  obtain ⟨i,succ⟩ := pred
  exact ⟨fresh,fun z => (z _ (IU4103.succMem succ)).elim,fun li => (li.2 ⟨i,succ⟩).elim⟩

theorem free_vertex (a : Actual s h D₀) (hd : M.mem d s.P.X) (hy : M.mem y s.P.X)
    (sh : ClosedShape s.P s.L s.W w) (ar : active s.P r)
    (rs : Rungs s.P s.L s.W y n w r l) :
    ∃ k, Vertex s.P s.L s.W (read M h.F d) y n w r k l := by
  by_cases z : IU4102.void (rank s.P.I r)
  · obtain ⟨k,fresh,base⟩ := fresh_digits s h a hd hy r l n w z
    exact ⟨k,fresh,fun _ => base,fun li => (li.1 z).elim⟩
  by_cases succ : ∃ i, IU4102.succ i (rank s.P.I r)
  · obtain ⟨k,fresh⟩ := spare (f:=id) (fun g => g) (fun _ _ e => e) w r
    exact ⟨k,successor_vertex succ fresh⟩
  obtain ⟨k,fresh,path⟩ := fresh_path s h a hd hy sh ar ⟨z,succ⟩ rs
  exact ⟨k,fresh,fun hz => (z hz).elim,fun _ => path⟩

theorem child_vertex {u p : M.obj} {j : N M} (ua : M.mem u s.P.a)
    (rel : IU4102.rel s.L u j.v (rank s.P.I r)) (mp : IU4103.maps p j.v M.omega) :
    ∃ v, Vertex s.P s.L s.W x y n w r (slotNumber s.W (rank s.P.I r) p j v) l := by
  have df : MapCode (slotNumber s.W (rank s.P.I r) p j) :=
    fun dj => slot_number_code s.W (V.const _) (V.const _) (Num.const _) dj
  obtain ⟨k,fresh⟩ := spare df (actual_child_fiber s.P.H s.trees.words ua rel mp).1 w r
  exact ⟨k,successor_vertex (tripleRankIsSucc s.P.H s.P.hw s.zero (s.allocation _ _ _ rel)) fresh⟩

end IU4101Lock
