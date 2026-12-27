import IU4101LockOpen
import IU4101CoreNewAddressed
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
open IU4101RecordKeyFilter IU4101ActualMixedChild IU4101MixedWarmChild IU4101FreshScalar
open IU4101ActualSuccessorNOR IU4101PhysicalPacketRoster IU4101UpperSemanticPlacement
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

variable {n r k l : N M}

def hasSlot (w r k : N M) := SourceUsed w (cp r k)

theorem has_slot_code (w r : N M) : TestCode (hasSlot w r) := by
  intro Γ A k dk
  apply D.exN
  exact meets_code (Num.const w) ((Num.const r).cp dk.up) (Num.norm (V.last A))

def slots (w r : N M) :=
  positions (hasSlot w r) (S (stack (fun i => hi (lo (look w i))) (lo w)))

theorem slot_index {i j : N M} (hit : Meets w i j) (eq : lo i = r) :
    ∃ t, t < lo (slots w r) ∧ look (slots w r) t = hi i := by
  apply (member_positions (has_slot_code w r) _ _).mpr
  constructor
  · obtain ⟨v,m,e⟩ := hit
    have b := stack_traces_bound (f:=fun a => hi (lo (look w a)))
      (graph_exists ((Num.const w).look (Num.norm (V.root M))).lo.hi) m
    exact ltS.mpr (by simpa only [e,lo_cp] using b)
  · exact ⟨j,by rw [← eq,IU4101DenseMixed.pair_split]; exact hit⟩

theorem slots_distinct {i j : N M} (a : i < lo (slots w r)) (b : j < lo (slots w r)) (ne : i ≠ j) :
    look (slots w r) i ≠ look (slots w r) j := by
  rcases IU823FO.total i j with (eq|ij)|ji
  · exact (ne eq).elim
  · exact ne_of_lt (increasing_positions (has_slot_code w r) _ i j ij b)
  · exact (ne_of_lt (increasing_positions (has_slot_code w r) _ j i ji a)).symm

def signs (w r : N M) (test : N M → Prop) :=
  tab (lo (slots w r)) (fun i => if ∃ j, Meets w (cp r (look (slots w r) i)) j ∧ test (hi j)
    then 1 else 0)

/-- Duplicates in a closed word give the same bit since the old
match is functional. There is one entry per occupied source slot. -/
theorem signs_read (cl : ClosedShape P L W w) {test : N M → Prop} (dt : TestCode test)
    {i j : N M} (hit : Meets w i j) (eq : lo i = r) :
    ∃ t, t < lo (slots w r) ∧ look (slots w r) t = hi i ∧
      (IU823FO.bool (look (signs w r test) t) = 1 ↔ test (hi j)) := by
  let val := fun a : N M => if ∃ j, Meets w (cp r (look (slots w r) a)) j ∧ test (hi j)
    then (1 : N M) else 0
  have code : Inside val := by
    apply graph_exists
    apply Num.cond _ (Num.const 1) (Num.const 0)
    apply D.exN
    let q := Num.norm (V.last (base M))
    exact (meets_code (Num.const w) ((Num.const r).cp
      ((Num.const (slots w r)).look (Num.norm (V.root M)).up)) q).and (dt q.hi)
  obtain ⟨t,ht,e⟩ := slot_index hit eq
  refine ⟨t,ht,e,?_⟩
  have same : cp r (look (slots w r) t) = i := by rw [e,← eq,IU4101DenseMixed.pair_split]
  have iff : (∃ j', Meets w i j' ∧ test (hi j')) ↔ test (hi j) := by
    constructor
    · rintro ⟨v,f,g⟩
      exact ((cl.1.1 _ _ _ _ f hit).mp rfl) ▸ g
    · exact fun g => ⟨_,hit,g⟩
  rw [signs,look_tab (a:=val) code ht]
  by_cases h : test (hi j)
  · simp [val,same,iff,h,IU823FO.bool,IU823FO.nz]
  · simp [val,same,iff,h,IU823FO.bool,IU823FO.nz.symm]

end IU4101Lock
